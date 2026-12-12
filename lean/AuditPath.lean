import Queen75.Exact
import Lean

/-! Confirm the main proof actually uses all three final completeness
theorems and the exhaustion of all initial profiles. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let (_, s) := ((CollectAxioms.collect ``Queen75.exact39).run env).run {}
  for ax in s.axioms do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
      throwError "Unexpected axiom {ax}"
  let required := [``Queen75.upper39, ``Queen75.no38, ``Queen75.nine_cases,
    ``Queen75.last_two_cases, ``Queen75.Unequal.strips,
    ``Queen75.no38_of_checks, ``Queen75.FourthLP.complete,
    ``Queen75.FourthLP.Restricted.complete, ``Queen75.OddLP.complete]
  for nm in required do
    unless s.visited.contains nm do
      throwError "Missing proof dependency {nm}"
    logInfo m!"Dependency confirmed: {nm}"
  let mut modules : NameSet := {}
  let mut count := 0
  for nm in s.visited do
    if let some idx := env.getModuleIdxFor? nm then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`Queen75).isPrefixOf mod then
        modules := modules.insert mod
        count := count + 1
  logInfo m!"Queen75.exact39 depends on {count} project declarations in {modules.toList.length} modules."
