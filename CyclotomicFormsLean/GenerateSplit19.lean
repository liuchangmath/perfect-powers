import Lean

/-! Reconstruct the two product proofs in GlobalSplit19.lean.
Only integers cross the boundary from PARI/GP. -/

private def polynomial (coeff : Array Int) : String := Id.run do
  let mut out := ""
  for j in [:coeff.size] do
    let i := coeff.size - 1 - j
    let a := coeff[i]!
    if a == 0 then continue
    if out.isEmpty then
      if a < 0 then out := "-"
    else
      out := out ++ (if a < 0 then " - " else " + ")
    let m := a.natAbs
    if i == 0 then out := out ++ toString m
    else
      if m != 1 then out := out ++ toString m ++ "*"
      out := out ++ (if i == 1 then "t" else s!"t^{i}")
  return if out.isEmpty then "0" else out

private def printProduct (n : Nat) (values : Array Int) : IO Unit := do
  IO.println s!"private theorem product{n} (t : R) (ht : t^9 + t^8 - 8*t^7 - 7*t^6 + 21*t^5 + 15*t^4 - 20*t^3 - 10*t^2 + 5*t + 1 = 0) :"
  IO.println s!"    ∏ i ∈ Finset.range 9, fac{n} (tracePoly t (i+1)) = {n} := by"
  for j in [:9] do
    let i := j+1
    let start := 36*j
    let r := polynomial (values.extract start (start+9))
    let q := polynomial (values.extract (start+9) (start+36))
    let prev := if j == 0 then "Finset.prod_range_zero" else s!"h{j}"
    IO.println s!"  have h{i} : ∏ i ∈ Finset.range {i}, fac{n} (tracePoly t (i+1)) ="
    IO.println s!"      {r} := by"
    IO.println s!"    rw [Finset.prod_range_succ,{prev},tr{i},fac{n}]"
    IO.println s!"    linear_combination ({q})*ht"
  IO.println "  exact h9"

def main : IO Unit := do
  let result ← IO.Process.output {cmd := "gp", args := #["-fq","split19.gp"]} (some "")
  unless result.exitCode == 0 && result.stderr.trimAscii.isEmpty do
    throw (IO.userError s!"PARI/GP failed {result.stderr}")
  let lines := result.stdout.trimAscii.toString.splitOn "\n"
  unless lines.length == 648 do throw (IO.userError "Incorrect certificate size")
  let data ← lines.mapM fun line ↦ do
    let some n := line.trimAscii.toString.toInt? | throw (IO.userError "Non-integer coefficient")
    unless n.natAbs < 10^9 do throw (IO.userError "Coefficient out of range")
    return n
  printProduct 37 (data.toArray.extract 0 324)
  IO.println ""
  printProduct 113 (data.toArray.extract 324 648)
