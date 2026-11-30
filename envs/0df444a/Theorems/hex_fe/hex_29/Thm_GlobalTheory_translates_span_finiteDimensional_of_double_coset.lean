-- Prove2me | Theorems.hex_fe.hex_29.Thm_GlobalTheory_translates_span_finiteDimensional_of_double_coset
-- name    : GlobalTheory.translates_span_finiteDimensional_of_double_coset
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:42:16.706578+00:00
-- url     : https://prove2.me/theorems/fe29b865-7126-5814-9034-0fd58a17d6f5
-- title:
--   Global Theory: translates span finite Dimensional of double coset
-- statement:
--   The Global Theory construction uses the translates span finite Dimensional of double coset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalTranslatesDecomposition.lean#L5-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalTranslatesDecomposition.lean#L5-L73

import Mathlib
import Definitions.hex_0e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalTranslatesDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.translates_span_finiteDimensional_of_double_coset :
    ∀ (A : Type) [CommGroup A] (Fn : A → ℂ) (Γ U S : Set A) (C : Finset A),
      (∀ γ ∈ Γ, ∀ t, Fn (γ * t) = Fn t) → (∀ u ∈ U, ∀ t, Fn (t * u) = Fn t) →
      (∀ t, ∃ γ ∈ Γ, ∃ c ∈ C, ∃ a ∈ S, ∃ u ∈ U, t = γ * c * a * u) →
      (∀ b : A, FiniteDimensional ℂ
        (Submodule.span ℂ (Set.range fun a : S => fun a' : S => Fn (b * a' * a)))) →
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun s : A => fun t => Fn (t * s))) := by sorry
