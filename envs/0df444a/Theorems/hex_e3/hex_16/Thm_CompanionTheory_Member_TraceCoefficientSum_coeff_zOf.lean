-- Prove2me | Theorems.hex_e3.hex_16.Thm_CompanionTheory_Member_TraceCoefficientSum_coeff_zOf
-- name    : CompanionTheory.Member.TraceCoefficientSum.coeff_zOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T21:03:26.327195+00:00
-- url     : https://prove2.me/theorems/e31649fe-bb36-5c50-b4fa-c81cfc080b79
-- title:
--   Trace Coefficient Sum: coeff z Of
-- statement:
--   The Trace Coefficient Sum construction uses the coeff z Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraSeriesWeightNonnegOfIdempotentGlnPr.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraSeriesWeightNonnegOfIdempotentGlnPr.lean#L13-L14

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_28.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesWeightNonnegOfIdempotentGlnPr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
open CompanionTheory CompanionTheory.Member CompanionTheory.Member.TraceCoefficientSum
variable {G : Type} [Group G] [Fintype G]

theorem CompanionTheory.Member.TraceCoefficientSum.coeff_zOf (χ : G → ℂ) (x : G) : (zOf χ).coeff x = χ 1 / (Fintype.card G : ℂ) * χ x⁻¹ := by sorry
