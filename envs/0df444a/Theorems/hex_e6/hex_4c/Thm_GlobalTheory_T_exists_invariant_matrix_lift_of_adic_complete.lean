-- Prove2me | Theorems.hex_e6.hex_4c.Thm_GlobalTheory_T_exists_invariant_matrix_lift_of_adic_complete
-- name    : GlobalTheory.T.exists_invariant_matrix_lift_of_adic_complete
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T20:36:27.948284+00:00
-- url     : https://prove2.me/theorems/e64c7cc2-6c4f-429b-97a7-bf5f40dd2c3e
-- title:
--   T: exists invariant matrix lift of adic complete
-- statement:
--   The T construction uses the exists invariant matrix lift of adic complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantMatrixLiftOfAdicCompleteStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsInvariantMatrixLiftOfAdicCompleteStatement.lean#L5-L6

import Mathlib
import Definitions.hex_ea.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantMatrixLiftOfAdicComplete
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantMatrixLiftOfAdicCompleteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_invariant_matrix_lift_of_adic_complete : ∀ (G : Type) [Group G] (A : Type) [CommRing A] (π : A), IsAdicComplete (Ideal.span {π}) A → ∀ (σ : G → A →+* A), (∀ g h a, σ (g * h) a = σ g (σ h a)) → (∀ g, σ g π = π) → ∀ (r : ℕ) (M : G →* Matrix (Fin r) (Fin r) A), (∀ g h i j, σ g (M h i j) = M h i j) → ∀ (S : Set (Subgroup G)), (∀ N ∈ S, N.Normal ∧ Finite (G ⧸ N) ∧ ∃ τ : A, (∀ g ∈ N, σ g τ = τ) ∧ ∑ᶠ x : G ⧸ N, σ x.out τ = 1) → (∀ N ∈ S, ∀ k : ℕ, ∃ N' ∈ S, N' ≤ N ∧ ∀ g ∈ N', ∀ i j, π ^ k ∣ (M g - 1) i j) → ∀ (W₀ : Matrix (Fin r) (Fin r) A), (∃ N ∈ S, ∀ g ∈ N, W₀.map (σ g) = W₀) → (∀ g i j, π ∣ (M g * W₀.map (σ g) - W₀) i j) → ∃ W : Matrix (Fin r) (Fin r) A, (∀ i j, π ∣ (W - W₀) i j) ∧ ∀ g, M g * W.map (σ g) = W := by sorry
