-- Prove2me | Theorems.hex_f7.hex_50.Thm_GlobalTheory_dvr_pow_mul_eq_unit_mul_pow_unif
-- name    : GlobalTheory.dvr_pow_mul_eq_unit_mul_pow_unif
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:20:38.485874+00:00
-- url     : https://prove2.me/theorems/f750ab0c-b01d-47c0-b061-1b7689483cdd
-- title:
--   Global Theory: dvr pow mul eq unit mul pow unif
-- statement:
--   The Global Theory construction uses the dvr pow mul eq unit mul pow unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrExistsUnitPowEqMulUniformizer.lean#L5-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DvrExistsUnitPowEqMulUniformizer.lean#L5-L42

import Mathlib
import Definitions.hex_4d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrExistsUnitPowEqMulUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.dvr_pow_mul_eq_unit_mul_pow_unif :
    ∀ (T V : Type) [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Algebra T V], Function.Injective (algebraMap T V) →
    ∀ (α : V) (ϖ u : T) (m k : ℕ), Irreducible ϖ → IsUnit u → 0 < k →
    α ^ (m * k) = algebraMap T V (u * ϖ ^ k) →
    ∃ γ : V, IsUnit γ ∧ α ^ m = γ * algebraMap T V ϖ ∧ γ ^ k = algebraMap T V u := by sorry
