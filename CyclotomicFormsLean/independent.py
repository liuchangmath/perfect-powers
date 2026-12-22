#!/usr/bin/env python3
"""Audit the 44 packed p=5, exponent-11 tables directly from the Lean text.

Run "python3 independent.py" in the unpacked Lake project (Python >= 3.8).
The only inputs are the Eleven_*.lean files, ElevenTable.lean and
eleven-intervals.csv. All arithmetic is integral. No Lean installation,
generator, object files, saved Python state, or third-party packages are used.

This checks the finite data and the interval assembly, not the mathematical
lemmas justifying the tests or the derivation of the upper bound on |z|.
"""

import csv
from math import gcd, isqrt
from pathlib import Path
import re
import sys

FIRST, STOP, REGION, CHUNK = 10_000, 2_175_000, 50_000, 64
STARTS = list(range(FIRST, STOP, REGION))
HEADER = ("module,first_index,end_exclusive,first_value,last_value,"
          "forbidden_divisor,one_prime_power,two_prime_powers,rows").split(",")
NS = "CyclotomicForms.Section9"
PROOF = re.compile(r"checked \(i := (\d+)\) \(len := (\d+)\) "
                   r"\(s := (0x[0-9a-fA-F]+)\) \(by decide \+kernel\)")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def inputs():
    # Permit an adjacent CSV in a release and a separate output directory
    # when auditing the development tree.
    root = Path.cwd()
    sources = [root / "CyclotomicForms/Section9",
               root / "CyclotomicFormsLean/CyclotomicForms/Section9"]
    reports = [root / "eleven-intervals.csv",
               root / "output/PP-Lean-continued/eleven-intervals.csv",
               root.parent / "output/PP-Lean-continued/eleven-intervals.csv",
               Path(__file__).resolve().parent / "eleven-intervals.csv"]
    src = next((d for d in sources if (d / "ElevenTable.lean").is_file()), None)
    csv_path = next((f for f in reports if f.is_file()), None)
    require(src is not None, "Cannot find CyclotomicForms/Section9/ElevenTable.lean")
    require(csv_path is not None, "Cannot find eleven-intervals.csv")
    return src, csv_path


def sieve(limit):
    """Odd-only sieve of Eratosthenes. Index i represents the integer 2*i+1."""
    flags = bytearray(b"\x01") * ((limit + 1) // 2)
    flags[0] = 0
    for p in range(3, isqrt(limit) + 1, 2):
        if flags[p // 2]:
            lo = p * p // 2
            flags[lo::p] = bytes((len(flags) - lo + p - 1) // p)
    return flags


def local(b, power, p, e, u, primes):
    require(5 < p <= b and p % 10 == 1 and primes[p // 2], "invalid prime")
    require(1 <= e <= 8 and b % (p ** e) == 0, "invalid base factor")
    n = p ** (11 * e)
    require(power % n == 0, "invalid prime-power modulus")
    require(u % p != 1 and pow(u, 5, n) == 1, "invalid fifth root")
    return n


def vector(n, bound, slope, d):
    r = d * slope % n
    require(d > bound and gcd(d, r) == 1 and (d + r) * bound < n,
            "short-vector test failed")


def fields(record, widths):
    for width in widths:
        yield record & ((1 << width) - 1)
        record >>= width


def single(b, record, primes):
    # Dense11.one uses a strict upper bound on the fourth root.
    p, e, bound, u, d, g = fields(record, (25, 3, 68, 272, 110, 110))
    power = b ** 11
    n = local(b, power, p, e + 1, u, primes)
    require(10 * power < bound ** 4, "single-factor radius too small")
    vector(n, bound, u, d)
    vector(n, bound, u * u, g)


def pair(b, record, primes):
    # Double11.valid uses the floor of the fourth root.
    p, e, q, f, bound, u, v, c = fields(record, (25, 3, 25, 3, 68, 272, 272, 272))
    power = b ** 11
    a = local(b, power, p, e + 1, u, primes)
    m = local(b, power, q, f + 1, v, primes)
    n = a * m
    require(p != q and power % n == 0, "invalid product of prime powers")
    require(bound == isqrt(isqrt(10 * power)), "wrong two-factor radius")
    require(c <= n + 1 and c % a == 1 and c % m == 0, "invalid CRT coefficient")
    # Solve the two congruences independently of the supplied coefficient.
    inverse = pow(a, -1, m)
    ds = fields(record >> 940, (204,) * 8)
    for i in (1, 2):
        x = pow(u, i, a)
        for j in (1, 2, 3, 4):
            y = pow(v, j, m)
            slope = x + a * (((y - x) * inverse) % m)
            vector(n, bound, slope, next(ds))


def check_chunk(stream, left, right, primes, counts):
    for k in range(left, right):
        b = 10 * k + 1
        tag = stream & 8191
        stream >>= 13
        try:
            if tag == 0:
                single(b, stream & ((1 << 588) - 1), primes)
                stream >>= 588
                counts[1] += 1
            elif tag == 1:
                pair(b, stream & ((1 << 2572) - 1), primes)
                stream >>= 2572
                counts[2] += 1
            else:
                # Dense11.bad needs a divisor, which may itself be composite.
                require(b % tag == 0 and tag % 10 != 1, "not a forbidden divisor")
                counts[0] += 1
                if not primes[tag // 2]:  # every divisor of this b is odd
                    counts[3] += 1
        except ValueError as exc:
            raise ValueError(f"k={k}, |z|={b}: {exc}") from exc
    require(stream == 0, f"unused high bits in block beginning at {left}")


def verify_joins(expression, leaves, expected):
    """Parse the binary join expression. Check both children at every join."""
    index = 0
    ordered = iter(leaves.items())

    def consume(token):
        nonlocal index
        require(expression.startswith(token, index), f"expected {token} at offset {index}")
        index += len(token)

    def tree():
        if expression.startswith("(", index):
            consume("(")
            a, b = tree()
            consume(".join ")
            c, d = tree()
            consume(")")
            require(b == c, f"nonconsecutive children at {b}, {c}")
            return a, d
        leaf = next(ordered, None)
        require(leaf is not None, "unexpected extra join leaf")
        consume(leaf[0])
        return leaf[1]

    require(tree() == expected, f"wrong root interval, expected {expected}")
    require(index == len(expression) and next(ordered, None) is None,
            "trailing text or missing join leaves")


def read_lines(path):
    text = path.read_text(encoding="utf-8")
    text = re.sub(r"/-!.*?-/", "", text, flags=re.DOTALL)
    return [line.strip() for line in text.splitlines() if line.strip()]


def region_file(path, start, end, primes):
    lines = read_lines(path)
    header = [f"import {NS}.Dense11", f"namespace {NS}.Dense11", "open MidTable",
              "set_option maxRecDepth 24000", "set_option maxHeartbeats 6000000"]
    require(lines[:len(header)] == header, "unexpected module header")
    parts = {}
    counts = [0, 0, 0, 0]
    cursor = len(header)
    for a in range(start, end, CHUNK):
        b = min(a + CHUNK, end)
        decl = f"private theorem part{a} : Clear 11 {a} {b} :="
        require(lines[cursor] == decl, f"incorrect declaration for part{a}")
        proof = PROOF.fullmatch(lines[cursor + 1])
        require(proof is not None and (int(proof[1]), int(proof[2])) == (a, b - a),
                f"wrong initial index, length or checking method at {a}")
        check_chunk(int(proof[3], 16), a, b, primes, counts)
        parts[f"part{a}"] = (a, b)
        cursor += 2
    require(len(lines) == cursor + 3 and
            lines[cursor] == f"theorem region{start} : Clear 11 {start} {end} :=" and
            lines[-1] == f"end {NS}.Dense11", "unexpected region declaration")
    verify_joins(lines[cursor + 1], parts, (start, end))
    return counts, len(parts)


def main():
    src, report = inputs()
    regions = {f"Dense11.region{a}": (a, min(a + REGION, STOP)) for a in STARTS}
    names = [f"Eleven_{a}" for a in STARTS]
    require({p.stem for p in src.glob("Eleven_*.lean")} == set(names),
            "missing or extra Eleven_*.lean file")
    top = read_lines(src / "ElevenTable.lean")
    imports = [f"import {NS}.{name}" for name in names]
    require(top[:-2] == imports + [f"namespace {NS}",
            f"theorem rest11 : MidTable.Clear 11 {FIRST} {STOP} :="] and
            top[-1] == f"end {NS}", "wrong imports or summary theorem")
    verify_joins(top[-2], regions, (FIRST, STOP))
    with report.open(newline="", encoding="utf-8-sig") as handle:
        rows = list(csv.reader(handle))
    require(len(rows) == len(names) + 1 and rows[0] == HEADER, "wrong CSV header or length")
    primes = sieve(10 * STOP)
    totals = [0, 0, 0, 0]
    blocks = 0
    print("Independent integer audit of p=5, exponent 11")
    print(",".join(HEADER))
    for name, (start, end), row in zip(names, regions.values(), rows[1:]):
        try:
            counts, chunks = region_file(src / (name + ".lean"), start, end, primes)
            require(sum(counts[:3]) == end - start, "wrong number of records")
            verified = [name] + list(map(str, (start, end, 10 * start + 1, 10 * end - 9,
                                               *counts[:3], end - start)))
            require(verified == row, f"CSV mismatch, expected {verified}")
        except (ValueError, IndexError) as exc:
            raise ValueError(f"{name}: {exc}") from exc
        print(",".join(verified), flush=True)
        totals = [x + y for x, y in zip(totals, counts)]
        blocks += chunks
    bad, one, two, composite = totals
    require(bad + one + two == STOP - FIRST, "incorrect overall count")
    print(f"PASS  {len(names):,} source tables plus ElevenTable.lean, {blocks:,} blocks")
    print(f"PASS  {STOP - FIRST:,} records at k in [{FIRST:,}, {STOP:,})")
    print(f"PASS  |z| = 10*k + 1 from {10*FIRST+1:,} through {10*STOP-9:,}")
    print(f"PASS  {bad:,} forbidden divisors ({composite:,} composite), "
          f"{one:,} single-factor and {two:,} two-factor certificates")
    print(f"PASS  {one+2*two:,} prime-power checks and {2*one+8*two:,} short-vector checks")
    print("PASS  all interval joins, imports and eleven-intervals.csv entries")
    print("Finite certificate audit only. No Lean compiler or proof checker was run.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, IndexError, RecursionError, csv.Error) as error:
        sys.exit(f"FAIL  {error}")
