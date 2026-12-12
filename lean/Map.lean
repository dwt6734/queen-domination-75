import Queen75
import Lean

/- Check the statements cited in the paper. Test the transitive proof
   dependencies separately from the files which happen to be imported. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let entries := [ ``Queen75.upper39,
    ``Queen75.frame_bound,
    ``Queen75.Unpaired.tight_coeff,
    ``Queen75.ZI.TwoW_zero,
    ``Queen75.balanced38,
    ``Queen75.nine_cases,
    ``Queen75.no_double_twenty,
    ``Queen75.Rect39.exclude,
    ``Queen75.Eq19.exclude,
    ``Queen75.Third.exclusions,
    ``Queen75.last_two_cases,
    ``Queen75.select_final_grid,
    ``Queen75.Four.selected_mod_four,
    ``Queen75.Large.nine,
    ``Queen75.Large.ten,
    ``Queen75.Unequal.strips,
    ``Queen75.Unequal.Placed.restricted,
    ``Queen75.FourthLP.complete,
    ``Queen75.FourthLP.Restricted.complete,
    ``Queen75.OddLP.complete,
    ``Queen75.no38,
    ``Queen75.exact39,
    ``Queen75.Standard.every_38_misses,
    ``Queen75.Standard.attacks_iff,
    ``Queen75.Standard.to_cover,
    ``Queen75.Standard.from_cover,
    ``Queen75.new_cells_at_least_27,
    ``Queen75.no38_of_checks,
    ``Queen75.exact_iff_no38,
    ``Queen75.queen_domination_75 ]
  let (_, deps) := ((CollectAxioms.collect ``Queen75.queen_domination_75).run env).run {}
  for ax in deps.axioms do
    unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
      throwError "Unexpected axiom {ax}"
  for n in entries do
    let some idx := env.getModuleIdxFor? n | throwError "Missing declaration {n}"
    let mod := env.header.moduleNames[idx.toNat]!
    let tag := if deps.visited.contains n then "dependency" else "related"
    logInfo m!"{n}   {mod}   {tag}"
  let mut mods : NameSet := {}
  for n in deps.visited do
    if let some idx := env.getModuleIdxFor? n then
      let mod := env.header.moduleNames[idx.toNat]!
      if (`Queen75).isPrefixOf mod then
        mods := mods.insert mod
        if mod == `Queen75.ReviewB || mod == `Queen75.ReviewEdges then
          throwError "Unexpected use of a review module {mod}"
  logInfo m!"The indexed theorem reaches {mods.toList.length} project modules."
  logInfo "Neither ReviewB nor ReviewEdges occurs in its proof dependencies."
  logInfo m!"Axioms: {deps.axioms}"
