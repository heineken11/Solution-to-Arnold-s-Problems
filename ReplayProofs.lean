import Lean.Replay
import Lean.Util.CollectAxioms

/-! Reload the project declarations as data. Initialize a separate environment
from external dependencies only. Send the project declarations through the
kernel again, then inspect the dependencies of every theorem. -/
open Lean

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let dir : System.FilePath := args.headD "."
  let names := ((← IO.FS.readFile "modules.txt").trim.splitOn "\n").map String.toName
  let mut ext : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut thms : Array Name := #[]
  let mut skipped := 0
  let mut dup := 0
  for m in names do
    let (md, _) ← readModuleData (dir / (m.toString ++ ".olean"))
    for i in md.imports do
      if !names.contains i.module && !ext.any (fun j => j.module == i.module) then
        ext := ext.push i
    for ci in md.constants do
      if let .axiomInfo _ := ci then
        throw (IO.userError s!"unexpected axiom in project {ci.name}")
      if let some prev := decls[ci.name]? then
        if prev.type != ci.type then
          throw (IO.userError s!"type conflict between generated declarations {ci.name}")
        dup := dup + 1
        continue
      if ci.isUnsafe || ci.isPartial then
        unless ci.name.toString.endsWith "._unsafe_rec" do
          throw (IO.userError s!"unexpected executable declaration {ci.name}")
        skipped := skipped + 1
      if let .thmInfo _ := ci then
        thms := thms.push ci.name
      decls := decls.insert ci.name ci
  IO.println s!"Loaded {names.length} source modules. Deduplicated {dup} shared declarations."
  IO.println s!"Excluded {skipped} compiler-generated unsafe or partial declarations."
  let base ← importModules ext {} 0
  for m in base.header.moduleNames do
    if names.contains m then
      throw (IO.userError s!"unexpected project module {m} in dependencies")
  let mut project := decls
  for (n, ci) in decls do
    if let some prev := base.find? n then
      if prev.type != ci.type then
        throw (IO.userError s!"type conflict with dependency {n}")
      IO.println s!"Matching declaration already present in dependencies {n}"
      project := project.erase n
  IO.println s!"Replaying {project.size - skipped} distinct safe declarations in a fresh environment."
  let fresh ← Environment.replay project base
  let mut st : CollectAxioms.State := {}
  for n in thms do
    unless fresh.contains n do
      throw (IO.userError s!"missing theorem {n}")
    let (_, next) := ((CollectAxioms.collect n).run fresh).run st
    st := next
  for a in st.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throw (IO.userError s!"unexpected axiom {a}")
  IO.println s!"Kernel replay passed. Audited {thms.size} theorem declarations, including generated helpers."
  IO.println s!"Transitive axioms {st.axioms}"
