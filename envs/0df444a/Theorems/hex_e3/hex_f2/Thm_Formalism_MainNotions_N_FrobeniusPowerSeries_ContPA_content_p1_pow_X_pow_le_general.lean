-- Prove2me | Theorems.hex_e3.hex_f2.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContPA_content_p1_pow_X_pow_le_general
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.content_p1_pow_X_pow_le_general
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:07:43.48032+00:00
-- url     : https://prove2.me/theorems/e3f20b9a-c810-57f3-91b8-633b0750f33c
-- title:
--   Cont PA: content p1 pow X pow le general
-- statement:
--   The Cont PA construction uses the content p1 pow X pow le general property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L297-L344
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/FormalSeriesValueAtTwoPointsGenericPoints.lean#L297-L344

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ContPA.content_p1_pow_X_pow_le_general (hl : (l : O) ∈ IsLocalRing.maximalIdeal O) (hl0 : (l : O) ≠ 0) (he : IsUnit e)
    (hu : IsUnit u) (hp : p1 = C (l : O) * e + u * X ^ l) (y b : ℕ) (hy : 1 ≤ y) (hb : 1 ≤ b) :
    cont ϖ (p1 ^ y) ((X : O⟦X⟧) ^ b) ≠ ⊤ ∧
    ((cont ϖ (p1 ^ y) ((X : O⟦X⟧) ^ b)).toNat : ℝ) ≤
      (IsDiscreteValuationRing.addVal O (l : O)).toNat * max 0 ((b : ℝ) / l - y + 2 + Real.logb l b) := by sorry
