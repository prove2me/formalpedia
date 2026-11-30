-- Prove2me | Theorems.hex_fd.hex_74.Thm_re_inner_holA
-- name    : re_inner_holA
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:22:01.636705+00:00
-- url     : https://prove2.me/theorems/fd749da1-7168-53de-8878-5bed57686578
-- title:
--   re inner hol A: re inner hol A
-- statement:
--   The quadratic form of `A_r`: `re ⟪z, A_r z⟫ = ∫₀^{2π} J(r,θ) |(W_r(θ) z)₀|² dθ`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1250-L1264
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1250-L1264

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem re_inner_holA (hG : DifferentiableOn ℂ G (ball 0 1)) {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    (z : L2N) :
    RCLike.re ⟪z, holA G k r z⟫_ℂ = ∫ θ in (0 : ℝ)..(2 * π), jac G r θ * ‖holW G k r θ z 0‖ ^ 2 := by sorry
