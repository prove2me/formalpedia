-- Prove2me | Theorems.hex_e7.hex_2b.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_p1_pow_eq_sum_image_choose_mul_X_pow
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.p1_pow_eq_sum_image_choose_mul_X_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:52:43.643042+00:00
-- url     : https://prove2.me/theorems/e72b4be4-9d7d-5aea-8712-0e8e26d761d2
-- title:
--   Cont PA: p1 pow eq sum image choose mul X pow
-- statement:
--   The Cont PA construction uses the p1 pow eq sum image choose mul X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L347-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L347-L352

import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_da.hex_0b.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_FormalSeriesValueAtTwoPointsGenericPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
open Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [hlp : Fact l.Prime] {p1 e u : O⟦X⟧}
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
omit hϖ

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.p1_pow_eq_sum_image_choose_mul_X_pow (hp : p1 = C (l : O) * e + u * X ^ l) (y : ℕ) :
    p1 ^ y = ∑ j ∈ (Finset.range (y + 1)).image (l * ·),
      (u ^ (j / l) * e ^ (y - j / l)) * C ((y.choose (j / l) : O) * (l : O) ^ (y - j / l)) * (X : O⟦X⟧) ^ j := by sorry
