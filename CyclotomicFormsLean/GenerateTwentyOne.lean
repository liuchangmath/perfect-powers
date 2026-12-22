import Lean

/-! Run with lake env lean --run GenerateTwentyOne.lean from the package root.
Only signed integers cross the GP boundary. The output goes to stdout so that a failed
run can never replace the checked certificate. -/

private def poly (v : String) (a : Array String) : String := Id.run do
  let mut terms := #[]
  for i in [:a.size] do
    let c := a[i]!
    if c != "0" then
      let p := if i == 1 then v else s!"{v}^{i}"
      let t := if i == 0 then c else if c == "1" then p else if c == "-1" then s!"-{p}"
        else s!"{c}*{p}"
      terms := terms.push t
  if terms.isEmpty then return "0"
  return "(" ++ (String.intercalate " + " terms.toList).replace "+ -" "- " ++ ")"

private def output (data : Array String) : IO Unit := do
  IO.println "import Mathlib.Tactic.LinearCombination"
  IO.println "import Mathlib.Tactic.FinCases"
  IO.println "import Mathlib.Data.ZMod.Basic"
  IO.println "\n/-! Generated with GenerateTwentyOne.lean and twentyone.gp. Checked by the kernel. -/"
  IO.println "namespace CyclotomicForms.Section6.TwentyOneData\n"
  for i in [:6] do
    IO.println s!"def point{i} : ZMod 43 := {data[i]!}"
  IO.println "\nabbrev Exp := Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3 × Fin 3"
  IO.println "private def log3 (a : ZMod 43) : Fin 3 :="
  IO.println s!"  if a = 1 then 0 else if a = {data[6]!} then 1 else 2\n"
  IO.println "def decode (a b c d e f : ZMod 43) : Exp :="
  let mut rows := #[]
  for i in [:6] do
    let mut terms := #[]
    for j in [:6] do
      let coef := data[7+6*i+j]!
      let v := #["a","b","c","d","e","f"][j]!
      if coef != "0" then terms := terms.push s!"{coef}*log3 {v}"
    rows := rows.push (String.intercalate " + " terms.toList)
  IO.println ("  (" ++ String.intercalate ",\n   " rows.toList ++ ")")
  IO.println "\ndef expr {R : Type*} [CommRing R] (x w : R) (i j k l : ℕ) : R :="
  IO.println "  w^i * (1-x*w)^j * (1-x^2*w)^k * (1-x^3*w)^l\n"
  IO.println "variable {R : Type*} [CommRing R] (x w : R)"
  IO.println "  (hx : x^6+x^5+x^4+x^3+x^2+x+1 = 0) (hw : w^2+w+1 = 0) (hn : ¬ (3:R) ∣ 1+2*w)\n"
  IO.println "include hx hw hn\n"
  let mut pos := 43
  let mut cases := ""
  for i in [:3] do
    for j in [:3] do
      for k in [:3] do
        for l in [:3] do
          if i+j+k+l == 0 then continue
          let xp := fun (off len : Nat) ↦ poly "x" (data.extract (pos+off) (pos+off+len))
          let v := xp 0 6
          let q := xp 6 12
          let t := xp 18 6
          let p := poly "w" ((Array.range 7).map fun m ↦ xp (24+13*m) 13)
          pos := pos + 115
          let name := s!"row{i}{j}{k}{l}"
          IO.println "set_option maxHeartbeats 2500000 in"
          IO.println s!"private theorem {name} :"
          IO.println s!"    ¬ (3:R) ∣ expr x w {i} {j} {k} {l} - expr x (-1-w) {i} {j} {k} {l} := by"
          IO.println "  rintro ⟨s,hs⟩"
          IO.println "  unfold expr at hs"
          IO.println s!"  apply hn\n  refine ⟨{v}*s-(1+2*w)*{t},?_⟩"
          IO.println s!"  linear_combination {v}*hs - {v}*{p}*hw - (1+2*w)*{q}*hx\n"
          cases := cases ++ s!"  · exact ({name} x w hx hw hn h).elim\n"
  IO.println "set_option maxHeartbeats 1600000 in"
  IO.println "theorem distinguish (i j k l : Fin 3)"
  IO.println "    (h : (3:R) ∣ expr x w i.val j.val k.val l.val - expr x (-1-w) i.val j.val k.val l.val) :"
  IO.println "    i = 0 ∧ j = 0 ∧ k = 0 ∧ l = 0 := by"
  IO.println "  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l\n  · exact ⟨rfl,rfl,rfl,rfl⟩"
  IO.println cases
  IO.println "end CyclotomicForms.Section6.TwentyOneData"

def main : IO Unit := do
  let r ← IO.Process.output {cmd := "gp", args := #["-fq", "twentyone.gp"]} (some "")
  unless r.exitCode == 0 && r.stderr.trimAscii.isEmpty do
    throw (IO.userError s!"PARI/GP failed {r.stderr}")
  let lines := r.stdout.trimAscii.toString.splitOn "\n"
  unless lines.length == 43 + 80 * 115 do throw (IO.userError "Incorrect certificate size")
  let numbers ← lines.mapM fun line ↦ do
    let some n := line.trimAscii.toString.toInt? | throw (IO.userError "Non-integer output")
    unless n.natAbs ≤ 10000 do throw (IO.userError "Coefficient too large")
    pure (toString n)
  output numbers.toArray
