-- Prove2me | Theorems.hex_f1.hex_cc.Thm_exists_finite_approx_path
-- name    : exists_finite_approx_path
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:07:58.377952+00:00
-- url     : https://prove2.me/theorems/f1cc09ab-8ac7-57c5-ba71-978221c56e21
-- title:
--   exists finite approx path: exists finite approx path
-- statement:
--   **Finite-dimensional approximation.**
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3308-L3427
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L3308-L3427

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Set Metric Filter Topology Complex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
set_option maxHeartbeats 1000000

theorem exists_finite_approx_path {U L : ℝ → E →L[ℂ] E} {b : ℝ} (hb : 0 ≤ b) (hU0 : U 0 = 1)
    (hUu : ∀ t ∈ Icc 0 b, U t ∈ unitary (E →L[ℂ] E))
    (hUd : ∀ t ∈ Icc 0 b, HasDerivWithinAt U (I • (U t * L t)) (Icc 0 b) t)
    (hLc : ContinuousOn L (Icc 0 b)) (hLp : ∀ t ∈ Icc 0 b, IsPosTraceClass (L t))
    (X₀ : Submodule ℂ E) [FiniteDimensional ℂ X₀] {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Submodule ℂ E) (_ : FiniteDimensional ℂ K) (V : ℝ → K →L[ℂ] K), X₀ ≤ K ∧ V 0 = 1 ∧
      (∀ t ∈ Icc 0 b, V t ∈ unitary (K →L[ℂ] K)) ∧
      (∀ t ∈ Icc 0 b, HasDerivWithinAt V (I • (V t * compress K (L t))) (Icc 0 b) t) ∧
      ∀ t ∈ Icc 0 b,
        ‖K.subtypeL ∘L V t ∘L K.orthogonalProjection + (1 - K.starProjection) - U t‖ ≤ ε := by sorry
