import Queen75
import Lean

/-!
# Audit all imported project declarations

The roots include every project theorem, including private and generated
theorems, and every other safe project declaration. Both namespace and
source module are inspected. A single cumulative traversal of the kernel
dependency graph covers all roots, including their external dependencies.
No assumption is made about the absence of private names.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut theorems := 0
  let mut privateTheorems := 0
  let mut state : CollectAxioms.State := {}
  let mut mods : NameSet := {}
  for (name, ci) in env.constants do
    if ci.isUnsafe && !ci.isTheorem then continue
    let inNamespace := (`Queen75).isPrefixOf (privateToUserName name)
    let inModule := (env.getModuleIdxFor? name).any fun idx =>
      (`Queen75).isPrefixOf env.header.moduleNames[idx.toNat]!
    unless inNamespace || inModule do continue
    if let some idx := env.getModuleIdxFor? name then
      mods := mods.insert env.header.moduleNames[idx.toNat]!
    let (_, s) := ((CollectAxioms.collect name).run env).run state
    state := s
    checked := checked + 1
    if ci.isTheorem then
      theorems := theorems + 1
      if isPrivateName name then privateTheorems := privateTheorems + 1
  if theorems == 0 then throwError "No Queen75 theorems found."
  for ax in state.axioms do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
      throwError "Disallowed dependency {ax}"
  unless state.visited.contains ``Queen75.exact39 &&
         state.visited.contains ``Queen75.queen_domination_75 do
    throwError "Missing final statement"
  logInfo m!"Audited {checked} project declarations in {mods.toList.length} declaring modules."
  logInfo m!"Of {theorems} theorems, {privateTheorems} were private and {theorems-privateTheorems} non-private."
  logInfo m!"Axioms in the combined dependency closure: {state.axioms}"
  logInfo "No disallowed axioms found."
