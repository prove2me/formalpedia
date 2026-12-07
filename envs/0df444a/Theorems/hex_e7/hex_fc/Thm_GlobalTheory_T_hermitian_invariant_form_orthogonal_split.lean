-- Prove2me | Theorems.hex_e7.hex_fc.Thm_GlobalTheory_T_hermitian_invariant_form_orthogonal_split
-- name    : GlobalTheory.T.hermitian_invariant_form_orthogonal_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:56:20.972516+00:00
-- url     : https://prove2.me/theorems/e7fc762d-b044-5771-83a7-462ad6460fbe
-- title:
--   T: hermitian invariant form orthogonal split
-- statement:
--   The T construction uses the hermitian invariant form orthogonal split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianInvariantFormOrthogonalSplitStatement.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianInvariantFormOrthogonalSplitStatement.lean#L7-L26

import Mathlib
import Definitions.hex_96.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianInvariantFormOrthogonalSplit
import Mathlib
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_84.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianInvariantFormOrthogonalSplitStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hermitian_invariant_form_orthogonal_split : ∀ {V G : Type} [AddCommGroup V] [Module ℂ V] [Group G] (ρ : G →* Module.End ℂ V)
    (B : V → V → ℂ) (D : Submodule ℂ V),
    (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, B (x + y) z = B x z + B y z) →
    (∀ c : ℂ, ∀ x ∈ D, ∀ y ∈ D, B (c • x) y = c * B x y) →
    (∀ x ∈ D, ∀ y ∈ D, B y x = starRingEnd ℂ (B x y)) →
    (∀ g, ∀ x ∈ D, ∀ y ∈ D, B (ρ g x) (ρ g y) = B x y) →
    (∀ x ∈ D, B x x = 0 → ∀ y ∈ D, B y x = 0) →
    ∀ (U : Submodule ℂ V), U ≤ D → ∀ (K₀ : Subgroup G) (P : Submodule ℂ V), P ≤ U →
    (∀ g, ∀ x ∈ P, ρ g x ∈ P) →
    (∀ Z : Submodule ℂ V, Z ≤ U → (∀ g, ∀ x ∈ Z, ρ g x ∈ Z) →
      ∀ u ∈ U, ∃ z ∈ Z, ∀ y ∈ Z, B y (u - z) = 0) →
    (∀ Z : Submodule ℂ V, Z ≤ U → (∀ g, ∀ x ∈ Z, ρ g x ∈ Z) → (∃ z ∈ Z, B z z ≠ 0) →
      ∃ a ∈ Z, (∀ k ∈ K₀, ρ k a = a) ∧ B a a ≠ 0) →
    (∃ s : Finset V, (↑s ⊆ (D : Set V)) ∧ ∀ y ∈ U, (∀ k ∈ K₀, ρ k y = y) →
      ∃ z ∈ Submodule.span ℂ (s : Set V), B (y - z) (y - z) = 0) →
    (∃ z ∈ P, B z z ≠ 0) →
    ∃ Z : Submodule ℂ V, Z ≤ P ∧ (∀ g, ∀ x ∈ Z, ρ g x ∈ Z) ∧ (∃ z ∈ Z, B z z ≠ 0) ∧
      ∀ Z₁ : Submodule ℂ V, Z₁ ≤ Z → (∀ g, ∀ x ∈ Z₁, ρ g x ∈ Z₁) →
        (∀ z ∈ Z₁, B z z = 0) ∨ ∀ z ∈ Z, ∃ z₁ ∈ Z₁, B (z - z₁) (z - z₁) = 0 := by sorry
