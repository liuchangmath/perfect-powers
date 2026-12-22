"""Check the printed cross-references against the source archive and Lean index.

Usage: python3 check_sources.py <TeX source ZIP> [log from CheckPaper.lean]
This optional check reads the archive without extracting or compiling it.
"""
import argparse
import collections
import csv
import hashlib
import re
from pathlib import Path
from zipfile import ZipFile

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("paper", type=Path)
parser.add_argument("log", nargs="?", type=Path)
args = parser.parse_args()

def require(ok, message):
    if not ok:
        raise SystemExit(message)

def rows(path):
    with path.open(encoding="utf-8", newline="") as f:
        yield from csv.DictReader(f, delimiter="\t")

index = list(rows(root/"proof-map.tsv"))
printed = []
with ZipFile(args.paper) as z:
    tex = {name: z.read(name).decode("utf-8") for name in z.namelist() if name.endswith(".tex")}
    used = set()
    def visit(name):
        require(name in tex and name not in used, "Missing or repeated source: "+name)
        used.add(name)
        for line, text in enumerate(tex[name].splitlines(), 1):
            for m in re.finditer(r"\\(input|LeanRef)\{([^}]+)\}", text):
                arg = m.group(2)
                if m.group(1) == "input":
                    visit(arg if arg.endswith(".tex") else arg+".tex")
                else:
                    full = arg if arg.startswith("OAI.") else "CyclotomicForms."+arg
                    printed.append((name, line, full))
    visit("main.tex")
    require(used == set(tex), "Unlinked TeX files")
    for entry in rows(root/"paper-sources.tsv"):
        key=entry["filename"]
        require(hashlib.sha256(z.read(key)).hexdigest() == entry["sha256"], "Source changed: "+key)
require(printed == [(r["tex_source"], int(r["tex_line"]), r["qualified_declaration"]) for r in index],
        "Citation order, name or location differs from the index")
names = {}
for r in index:
    n = r["qualified_declaration"]
    source = root/r["lean_source"]
    location = int(r["lean_line"])
    line = source.read_text(encoding="utf-8").splitlines()[location-1]
    require(n.split(".")[-1] in line, "Check source location: "+n)
    mod = r["lean_source"][:-5].replace("/",".")
    names[n] = (r["dependency"],mod)
code = (root/"CheckPaper.lean").read_text(encoding="utf-8")
listed = code.split("let cited : List Name := [",1)[1].split("]",1)[0]
require({x.strip().lstrip(chr(96)) for x in listed.split(",")} == set(names), "Lean citation list differs")
if args.log:
    log = args.log.read_text(encoding="utf-8")
    checks = {n:(tag,mod) for tag,n,mod in re.findall(r"^REF (\w+) (\S+) (\S+)$",log,re.M)}
    require(checks==names and "required dependencies." in log, "Proof check log differs")
print(f"PASS: {len(tex)} TeX files, {len(printed)} occurrences, {len(names)} distinct declarations.")
print(dict(collections.Counter(tag for tag,_ in names.values())))
