-- Prove2me | Theorems.hex_e1.hex_20.Thm_GlobalTheory_FactorDepth_exp_eq_of_log_hom
-- name    : GlobalTheory.FactorDepth.exp_eq_of_log_hom
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:39:07.583572+00:00
-- url     : https://prove2.me/theorems/e1200234-2f99-5c28-80f7-d1d8754fd19d
-- title:
--   Factor Depth: exp eq of log hom
-- statement:
--   The Factor Depth construction uses the exp eq of log hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetFactorDepthInChartChartIndependent.lean#L18-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetFactorDepthInChartChartIndependent.lean#L18-L40

import Mathlib
import Definitions.hex_90.hex_87.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyValExtOfOverLa
import Definitions.hex_ab.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_NuAlgLeOfCharts
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_42.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GermLinearPartCoordinatePointZero
import Definitions.hex_51.hex_e4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_TangentEqLcZero
import Definitions.hex_a1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFactorDepthInChartChartIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FactorDepth
open MvPowerSeries ReciprocityTheory.PGsh GlobalTheory.FGDepth
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}

theorem GlobalTheory.FactorDepth.exp_eq_of_log_hom {d : ℕ} (G G' : LogFGL v d) (Φ : Fin d → MvPowerSeries (Fin d) C)
    (h0 : ∀ e, constantCoeff (Φ e) = 0) (M : Matrix (Fin d) (Fin d) C)
    (hl : ∀ e, subst Φ (G.lg e) = ∑ f, M e f • G'.lg f) {τ : Type} (w w' : Fin d → MvPowerSeries τ C)
    (hw' : ∀ e, constantCoeff (w' e) = 0) (hw : ∀ e, w e = ∑ f, M e f • w' f) (e : Fin d) :
    subst w (expOf G e) = subst (fun f => subst w' (expOf G' f)) (Φ e) := by sorry
