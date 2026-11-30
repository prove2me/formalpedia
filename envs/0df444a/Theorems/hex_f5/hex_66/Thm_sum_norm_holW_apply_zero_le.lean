-- Prove2me | Theorems.hex_f5.hex_66.Thm_sum_norm_holW_apply_zero_le
-- name    : sum_norm_holW_apply_zero_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:25:33.754273+00:00
-- url     : https://prove2.me/theorems/f566557f-f7be-56ac-aced-bb4edb1db989
-- title:
--   sum norm hol W apply zero le: sum norm hol W apply zero le
-- statement:
--   Bessel's inequality for the vectors `W_r(θ)^* e₀`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L125-L136
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L125-L136

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem sum_norm_holW_apply_zero_le (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * π)) {n : ℕ} {v : Fin n → L2N}
    (hv : Orthonormal ℂ v) : ∑ i, ‖holW G k r θ (v i) 0‖ ^ 2 ≤ 1 := by sorry
