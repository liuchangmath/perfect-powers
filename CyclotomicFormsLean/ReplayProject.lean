import Lean.CoreM
import Lean.Replay

/-!
Replay the project's declarations in dependency order in one kernel
environment. The base imports outside CyclotomicForms are trusted here.
This standalone tool is never imported into the proof library.
-/

open Lean

namespace ProjectReplay

structure Plan where
  seen : NameSet := {}
  base : Array Import := #[]
  modules : Array (Name × ModuleData) := #[]

def isProject (m : Name) : Bool := (`CyclotomicForms).isPrefixOf m

partial def visit (m : Name) : StateT Plan IO Unit := do
  if (← get).seen.contains m then return
  modify fun p => { p with seen := p.seen.insert m }
  if !isProject m then
    modify fun p => { p with base := p.base.push {module := m} }
    return
  let file ← findOLean m
  let mut files := #[file]
  let server := OLeanLevel.server.adjustFileName file
  let priv := OLeanLevel.private.adjustFileName file
  if ← server.pathExists then
    files := files.push server
    if ← priv.pathExists then files := files.push priv
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then
    throw <| IO.userError s!"empty module {m}"
  else
    let data := parts[parts.size-1].1
    for dep in parts[0].1.imports do visit dep.module
    modify fun p => { p with modules := p.modules.push (m, data) }

def run : IO Unit := do
  initSearchPath (← findSysroot)
  let (_, plan) ← (visit `CyclotomicForms).run {}
  let base ← importModules plan.base {} 0
  for m in base.header.moduleNames do
    if isProject m then throw <| IO.userError s!"project module in base: {m}"
  let mut k := base.toKernelEnv
  let mut count := 0
  for (m, data) in plan.modules do
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if let .axiomInfo _ := ci then throw <| IO.userError s!"project axiom: {ci.name}"
      decls := decls.insert ci.name ci
    unless decls.size == data.constants.size do throw <| IO.userError s!"duplicate in {m}"
    try
      k ← k.replay decls
    catch e =>
      throw <| IO.userError s!"failed in {m}: {e}"
    count := count + decls.size
    IO.println s!"replayed {m} {decls.size}"
    (← IO.getStdout).flush
  IO.println s!"PASS {plan.modules.size} modules, {count} declarations"

end ProjectReplay

def main : IO Unit := ProjectReplay.run
