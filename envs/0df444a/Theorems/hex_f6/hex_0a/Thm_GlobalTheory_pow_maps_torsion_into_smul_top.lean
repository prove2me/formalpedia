-- Prove2me | Theorems.hex_f6.hex_0a.Thm_GlobalTheory_pow_maps_torsion_into_smul_top
-- name    : GlobalTheory.pow_maps_torsion_into_smul_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:34:29.827973+00:00
-- url     : https://prove2.me/theorems/f60a5089-c853-4266-a64f-ba1aaa05d370
-- title:
--   Global Theory: pow maps torsion into smul top
-- statement:
--   The Global Theory construction uses the pow maps torsion into smul top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowMapsTorsionIntoSmulTop.lean#L7-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowMapsTorsionIntoSmulTop.lean#L7-L65

import Mathlib
import Definitions.hex_c9.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowMapsTorsionIntoSmulTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Submodule

theorem GlobalTheory.pow_maps_torsion_into_smul_top (R : Type) [CommRing R] [IsDedekindDomain R] (M : Type)
    [AddCommGroup M] [Module R M] (I J : Ideal R) (f : M →ₗ[R] M) (m : ℕ) :
    I.IsMaximal → J ≠ ⊥ → (∀ x, (f ^ m) x ∈ I • (⊤ : Submodule R M)) →
      ∃ j : ℕ, ∀ y : M, (∀ a ∈ I, a • y ∈ J • (⊤ : Submodule R M)) →
        (f ^ j) y ∈ J • (⊤ : Submodule R M) := by sorry
