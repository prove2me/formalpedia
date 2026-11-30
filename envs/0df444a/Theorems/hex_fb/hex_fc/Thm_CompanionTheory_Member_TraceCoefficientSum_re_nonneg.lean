-- Prove2me | Theorems.hex_fb.hex_fc.Thm_CompanionTheory_Member_TraceCoefficientSum_re_nonneg
-- name    : CompanionTheory.Member.TraceCoefficientSum.re_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:12:59.808264+00:00
-- url     : https://prove2.me/theorems/fbfc42b2-1070-52cc-a448-8d972a8059bb
-- title:
--   Trace Coefficient Sum: re nonneg
-- statement:
--   The Trace Coefficient Sum construction uses the re nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraSeriesWeightNonnegOfIdempotentGlnPr.lean#L45-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraSeriesWeightNonnegOfIdempotentGlnPr.lean#L45-L53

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

theorem CompanionTheory.Member.TraceCoefficientSum.re_nonneg (a : MonoidAlgebra ℂ G) (ha : a * a = a) (χ : G → ℂ) (hχ : IsIrr χ) :
    0 ≤ ((a * zOf χ).coeff 1).re := by sorry
