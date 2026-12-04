-- Prove2me | Theorems.hex_e0.hex_5d.Thm_GlobalTheory_Katz_SubstCalc_constantCoeff_subst_of_zero
-- name    : GlobalTheory.Katz.SubstCalc.constantCoeff_subst_of_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:37:15.987759+00:00
-- url     : https://prove2.me/theorems/e05dafe6-fa45-51e1-ab82-81e2761a5087
-- title:
--   Subst Calc: constant Coeff subst of zero
-- statement:
--   The Subst Calc construction uses the constant Coeff subst of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesEvalTwoGroupsRules.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowerSeriesEvalTwoGroupsRules.lean#L15-L22

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_54.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalTwoGroupsRules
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
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz GlobalTheory.Katz.SubstCalc
variable {R : Type} [CommRing R]

theorem GlobalTheory.Katz.SubstCalc.constantCoeff_subst_of_zero {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) :
    constantCoeff (subst a f) = constantCoeff f := by sorry
