-- Prove2me | Theorems.hex_de.hex_a8.Thm_GlobalTheory_ChartPsh_isPsh_chart_sum
-- name    : GlobalTheory.ChartPsh.isPsh_chart_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:12:42.433285+00:00
-- url     : https://prove2.me/theorems/dea86ec7-a56c-45ab-a0ad-98daf800979c
-- title:
--   Chart Psh: is Psh chart sum
-- statement:
--   The Chart Psh construction uses the is Psh chart sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartPotentialContinuousOn.lean#L60-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartPotentialContinuousOn.lean#L60-L90

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_76.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPotentialContinuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ChartPsh
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic
variable {D : ℕ} {Y : Type} [TopologicalSpace Y]

theorem GlobalTheory.ChartPsh.isPsh_chart_sum : ∀ (D : ℕ) (Y : Type) [TopologicalSpace Y] (A : ReciprocityTheory.AnForm.M.FinHolAtlas D Y)
    (Θ : ReciprocityTheory.AnForm.M.LocPot Y) (u : Y → ℝ) (S : Set Y) (x : Y)
    (Φ : OpenPartialHomeomorph Y (Fin D → ℂ)), IsOpen S → ReciprocityTheory.AnForm.M.IsPotential A Θ →
    A.SmoothOn S u → GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.SumNonnegOn A Θ u S → ReciprocityTheory.AnForm.M.IsCompatChart A Φ →
    IsOpen (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) ∧
    ContinuousOn (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) ∧
    ReciprocityTheory.AnForm.A.IsPsh (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S)) (fun w => 2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) ∧
    ∀ κ : ℝ, ReciprocityTheory.AnForm.A.IsPsh (Φ.target ∩ Φ.symm ⁻¹' (Θ.U x ∩ S))
      (fun w => max (2 * Θ.φ x (Φ.symm w) + u (Φ.symm w)) (-κ)) := by sorry
