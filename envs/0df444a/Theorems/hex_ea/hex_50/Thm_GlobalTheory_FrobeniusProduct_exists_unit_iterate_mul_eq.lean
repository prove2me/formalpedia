-- Prove2me | Theorems.hex_ea.hex_50.Thm_GlobalTheory_FrobeniusProduct_exists_unit_iterate_mul_eq
-- name    : GlobalTheory.FrobeniusProduct.exists_unit_iterate_mul_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T13:40:07.366445+00:00
-- url     : https://prove2.me/theorems/ea50c970-85be-4608-88c5-f467cd54ac3c
-- title:
--   Frobenius Product: exists unit iterate mul eq
-- statement:
--   The Frobenius Product construction uses the exists unit iterate mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUnitFrobeniusIterateProductEq.lean#L40-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsUnitFrobeniusIterateProductEq.lean#L40-L109

import Mathlib
import Definitions.hex_3d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsUnitFrobeniusIterateProductEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FrobeniusProduct

theorem GlobalTheory.FrobeniusProduct.exists_unit_iterate_mul_eq :
    ∀ (A : Type) [CommRing A] (p : ℕ), IsAdicComplete (Ideal.span {(p : A)}) A →
      ∀ (φ : A →+* A) (u : A), IsUnit u →
        (∀ r : ℕ, ∃ M : ℕ, ∀ m ≥ M, (⇑φ)^[m] u - 1 ∈ Ideal.span {(p : A)} ^ r) →
          ∀ n : ℕ, 0 < n → ∃ c : A, IsUnit c ∧ (⇑φ)^[n] c * (⇑φ)^[n - 1] u = c := by sorry
