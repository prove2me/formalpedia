-- Prove2me | Theorems.hex_f2.hex_7c.Thm_GlobalTheory_expansion_restrict_two_characters
-- name    : GlobalTheory.expansion_restrict_two_characters
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:26:37.020404+00:00
-- url     : https://prove2.me/theorems/f27c389d-55e3-4f92-9cae-ff292c955848
-- title:
--   Global Theory: expansion restrict two characters
-- statement:
--   The Global Theory construction uses the expansion restrict two characters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpansionRestrictionTwoCharacters.lean#L6-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpansionRestrictionTwoCharacters.lean#L6-L79

import Mathlib
import Definitions.hex_59.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionRestrictionTwoCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.expansion_restrict_two_characters : (∀ (G : Type) [CommGroup G] (L : G → ℝ), (∀ x y, L (x * y) = L x + L y) → (∃ t, L t ≠ 0) → ∀ (ι : Type) [Fintype ι] (χ : ι → G →* ℂˣ), Function.Injective χ → ∀ (P : ι → ℂ[X]), (∀ t, ∑ i, (P i).eval ((L t : ℝ) : ℂ) * ((χ i t : ℂˣ) : ℂ) = 0) → ∀ i, P i = 0) → ∀ (T : Type) [CommGroup T] (L : T → ℝ), (∀ x y, L (x * y) = L x + L y) → ∀ (N : ℕ) (χ : Fin N → T →* ℂˣ) (P : Fin N → ℂ[X]), Function.Injective χ → ∀ (H : Subgroup T) (ψ₁ ψ₂ : T →* ℂˣ), (∃ x ∈ H, L x ≠ 0) → (∀ s, ∃ p q : ℂ, ∀ x ∈ H, ∑ i, (P i).eval ((L (x * s) : ℝ) : ℂ) * ((χ i (x * s) : ℂˣ) : ℂ) = p * ((ψ₁ x : ℂˣ) : ℂ) + q * ((ψ₂ x : ℂˣ) : ℂ)) → ∀ i, P i ≠ 0 → derivative (P i) = 0 ∧ ((∀ x ∈ H, χ i x = ψ₁ x) ∨ ∀ x ∈ H, χ i x = ψ₂ x) := by sorry
