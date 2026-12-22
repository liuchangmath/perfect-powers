import Lean

/-! Run with lake env lean --run GenerateFifteen.lean from the package root.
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
  IO.println "\n/-! Generated with GenerateFifteen.lean and fifteen.gp. Checked by the kernel. -/"
  IO.println "namespace CyclotomicForms.Section6.FifteenData\n"
  for i in [:4] do
    IO.println s!"def point{i} : ZMod 31 := {data[i]!}"
  IO.println "\ndef expr {R : Type*} [CommRing R] (x w : R) (i j k : ℕ) : R :="
  IO.println "  w^i * (1-x*w)^j * (1-x^2*w)^k\n"
  IO.println "variable {R : Type*} [CommRing R] (x w : R)"
  IO.println "  (hx : x^4+x^3+x^2+x+1 = 0) (hw : w^2+w+1 = 0) (hn : ¬ (3:R) ∣ 1+2*w)\n"
  IO.println "include hx hw hn\n"
  let mut pos := 4
  let mut cases := ""
  for i in [:3] do
    for j in [:3] do
      for k in [:3] do
        if i+j+k == 0 then continue
        let xp := fun (off len : Nat) ↦ poly "x" (data.extract (pos+off) (pos+off+len))
        let v := xp 0 4
        let q := xp 4 6
        let t := xp 10 4
        let p := poly "w" ((Array.range 5).map fun m ↦ xp (14+7*m) 7)
        pos := pos + 49
        let name := s!"row{i}{j}{k}"
        IO.println "set_option maxHeartbeats 800000 in"
        IO.println s!"private theorem {name} :"
        IO.println s!"    ¬ (3:R) ∣ expr x w {i} {j} {k} - expr x (-1-w) {i} {j} {k} := by"
        IO.println "  rintro ⟨s,hs⟩"
        IO.println "  unfold expr at hs"
        IO.println s!"  apply hn\n  refine ⟨{v}*s-(1+2*w)*{t},?_⟩"
        IO.println s!"  linear_combination {v}*hs - {v}*{p}*hw - (1+2*w)*{q}*hx\n"
        cases := cases ++ s!"  · exact ({name} x w hx hw hn h).elim\n"
  IO.println "theorem distinguish (i j k : Fin 3)"
  IO.println "    (h : (3:R) ∣ expr x w i.val j.val k.val - expr x (-1-w) i.val j.val k.val) :"
  IO.println "    i = 0 ∧ j = 0 ∧ k = 0 := by"
  IO.println "  fin_cases i <;> fin_cases j <;> fin_cases k\n  · exact ⟨rfl,rfl,rfl⟩"
  IO.println cases
  IO.println "end CyclotomicForms.Section6.FifteenData"

def main : IO Unit := do
  let r ← IO.Process.output {cmd := "gp", args := #["-fq", "fifteen.gp"]} (some "")
  unless r.exitCode == 0 && r.stderr.trimAscii.isEmpty do
    throw (IO.userError s!"PARI/GP failed {r.stderr}")
  let lines := r.stdout.trimAscii.toString.splitOn "\n"
  unless lines.length == 4 + 26 * 49 do throw (IO.userError "Incorrect certificate size")
  let numbers ← lines.mapM fun line ↦ do
    let some n := line.trimAscii.toString.toInt? | throw (IO.userError "Non-integer output")
    unless n.natAbs ≤ 10000 do throw (IO.userError "Coefficient too large")
    pure (toString n)
  output numbers.toArray
