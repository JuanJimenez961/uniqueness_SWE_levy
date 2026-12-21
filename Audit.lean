import WavePLC
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-!
# Reproducible audit

Run from the repository root with `lake env lean Audit.lean`.
An ordinary import exposes private helpers to this check. Select declarations
by their defining module so that a different namespace cannot hide them.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  for path in (← System.FilePath.walkDir "WavePLC") do
    if path.extension != some "lean" then continue
    let owner := (String.intercalate "." (path.withExtension "").components).toName
    unless env.header.moduleNames.contains owner do
      throwError "Source file {path} was omitted from the library import graph"
    modules := modules + 1
  let mut project : Nat := 0
  let mut integration : Nat := 0
  let mut used : NameSet := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if (`WavePLC).isPrefixOf owner then
      project := project + 1
    else if (`LevyIntegration).isPrefixOf owner then
      integration := integration + 1
    else
      continue
    if info.isAxiom then throwError "Axiom {name} declared in {owner}"
    for ax in (← collectAxioms name) do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{owner} declaration {name} depends on {ax}"
      used := used.insert ax
  if modules == 0 || project == 0 || integration == 0 then
    throwError "Incomplete audit of WavePLC or LevyIntegration"
  logInfo m!"All {modules} source modules are imported by WavePLC."
  logInfo m!"Checked {project} WavePLC declarations and {integration} LevyIntegration declarations."
  logInfo m!"Axioms used across both libraries: {used.toList}."

#print axioms WavePLC.SPA.theorem_3_1a
#print axioms WavePLC.SPA.theorem_3_1b
#print axioms WavePLC.SPA.theorem_3_1b_index
#print axioms WavePLC.SPA.remark_3_2_one
#print axioms WavePLC.SPA.remark_3_2_two
#print axioms WavePLC.SPA.theorem_3_3_one
#print axioms WavePLC.SPA.theorem_3_3_two
#print axioms WavePLC.SPA.remark_3_4_one
#print axioms WavePLC.SPA.remark_3_4_two
#print axioms WavePLC.chong_lemma_6_2
#print axioms WavePLC.Cutoff.local_identity
#print axioms WavePLC.Cutoff.convolution_one
#print axioms WavePLC.Cutoff.convolution_two
#print axioms WavePLC.Cutoff.singleton_volume
#print axioms WavePLC.Domain.backward_closed
#print axioms WavePLC.greenOne_power
#print axioms WavePLC.greenTwo_mass
#print axioms WavePLC.Cutoff.fixed_cutoff_one
#print axioms WavePLC.Cutoff.fixed_cutoff_two
#print axioms WavePLC.simplex_integral
#print axioms WavePLC.factorial_bound
#print axioms WavePLC.DifferenceStep.fixed_zero
#print axioms WavePLC.High.moment_all
#print axioms WavePLC.Cutoff.Family.construct
#print axioms WavePLC.Cutoff.Family.moments_one
#print axioms WavePLC.Appendix.boundedMild_iff
#print axioms WavePLC.Appendix.stop_at_input
#print axioms WavePLC.Appendix.stopped_mean_le
#print axioms WavePLC.Appendix.stopped_mean_limit
#print axioms WavePLC.Appendix.remove_stopping
#print axioms WavePLC.Appendix.delete_jumps
#print axioms WavePLC.Appendix.local_identity
#print axioms WavePLC.tau_eq_paperClock
#print axioms WavePLC.tau_tie_positive
#print axioms WavePLC.unique_on_domains
#print axioms WavePLC.Examples.line_example
#print axioms WavePLC.Examples.plane_example
#print axioms WavePLC.tau_survival
#print axioms WavePLC.tau_escape
#print axioms WavePLC.spatial_clocks
#print axioms WavePLC.daniell_iff
#print axioms LevyIntegration.Noise.daniell_criterion
#print axioms LevyIntegration.Noise.extension_iff_integral

-- Further declarations cited by the coverage tables.
#print axioms WavePLC.tau_stopping
#print axioms WavePLC.tau_mono
#print axioms WavePLC.tau_domain
#print axioms WavePLC.DataOne.freeWave
#print axioms WavePLC.DataTwo.freeWave
#print axioms WavePLC.Cutoff.successive
#print axioms WavePLC.Cutoff.error
#print axioms WavePLC.Cutoff.consistent_on_slab
#print axioms WavePLC.Cutoff.predictable_paste
#print axioms WavePLC.Cutoff.paste_agrees
#print axioms WavePLC.Cutoff.nested
#print axioms WavePLC.Appendix.multiplier
#print axioms WavePLC.Appendix.cutoff_exists_iff
