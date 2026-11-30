-- Prove2me | Theorems.hex_f6.hex_06.Thm_phase_window
-- name    : phase_window
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:31:45.545279+00:00
-- url     : https://prove2.me/theorems/f6063684-ef1a-5163-a4cc-e2d7a3d4e7b8
-- title:
--   phase window: phase window
-- statement:
--   **Eigenphases on a window.** Let `V` be a unitary path on `[s₁, s₂]` with right derivative
--   `V' = i V A`, `A(t)` self-adjoint, such that `e^{iβ}` is never an eigenvalue of `V(t)`. Then there
--   are continuous functions `φ_k` such that `e^{i φ_k(t)}` are the eigenvalues of `V(t)` (with an
--   orthonormal eigenbasis) and `φ_k` has right derivative `re ⟪u_k, A(t) u_k⟫` for some orthonormal
--   basis `u`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4847-L4937
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L4847-L4937

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem phase_window {n : ℕ} (hn : finrank ℂ F = n) {V A : ℝ → F →L[ℂ] F} {s₁ s₂ β : ℝ}
    (hs : s₁ ≤ s₂)
    (hVu : ∀ t ∈ Icc s₁ s₂, V t ∈ unitary (F →L[ℂ] F))
    (hVc : ContinuousOn V (Icc s₁ s₂))
    (hVd : ∀ t ∈ Ico s₁ s₂, HasDerivWithinAt V (I • (V t * A t)) (Ici t) t)
    (hAs : ∀ t ∈ Ico s₁ s₂, IsSelfAdjoint (A t))
    (hβ : ∀ t ∈ Icc s₁ s₂, IsUnit (1 - exp (-(β * I)) • V t)) :
    ∃ φ : Fin n → ℝ → ℝ,
      (∀ k, Continuous (φ k)) ∧
      (∀ t ∈ Icc s₁ s₂, ∃ e : OrthonormalBasis (Fin n) ℂ F,
        ∀ k, V t (e k) = exp (φ k t * I) • e k) ∧
      (∀ t ∈ Ico s₁ s₂, ∃ u : OrthonormalBasis (Fin n) ℂ F,
        ∀ k, HasDerivWithinAt (φ k) (RCLike.re ⟪u k, A t (u k)⟫_ℂ) (Ici t) t) ∧
      (∀ k t, φ k t ∈ Ioo (β - 2 * Real.pi) β) := by sorry
