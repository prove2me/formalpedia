-- Prove2me | Theorems.hex_e4.hex_36.Thm_exists_uniform_tail_subspace
-- name    : exists_uniform_tail_subspace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:38.253289+00:00
-- url     : https://prove2.me/theorems/e436ddd5-120b-5022-8d2a-110df6be4b9f
-- title:
--   exists uniform tail subspace: exists uniform tail subspace
-- statement:
--   **Uniform tail subspace.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3161-L3198
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3161-L3198

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem exists_uniform_tail_subspace {L : ℝ → E →L[ℂ] E} {b : ℝ}
    (hLc : ContinuousOn L (Icc 0 b)) (hLp : ∀ t ∈ Icc 0 b, IsPosTraceClass (L t))
    (X₀ : Submodule ℂ E) [FiniteDimensional ℂ X₀] {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Submodule ℂ E, FiniteDimensional ℂ K ∧ X₀ ≤ K ∧
      ∀ t ∈ Icc 0 b, ∀ y ∈ Kᗮ, RCLike.re ⟪y, L t y⟫_ℂ ≤ ε * ‖y‖ ^ 2 := by sorry
