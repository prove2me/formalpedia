-- Prove2me | Theorems.hex_dc.hex_a5.Thm_norm_deriv_le_of_admissible
-- name    : norm_deriv_le_of_admissible
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:24.654696+00:00
-- url     : https://prove2.me/theorems/dca54a59-d74f-51a9-9e3b-d77073ad008e
-- title:
--   norm deriv le of admissible: norm deriv le of admissible
-- statement:
--   Cauchy estimate for admissible maps.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2619-L2627
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L2619-L2627

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set

theorem norm_deriv_le_of_admissible {Ω : Set ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : closedBall z₀ r ⊆ Ω) {f : ℂ → ℂ} (hf : Admissible Ω z₀ f) :
    ‖deriv f z₀‖ ≤ 1 / r := by sorry
