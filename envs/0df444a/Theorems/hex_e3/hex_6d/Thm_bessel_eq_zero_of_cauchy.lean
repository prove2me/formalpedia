-- Prove2me | Theorems.hex_e3.hex_6d.Thm_bessel_eq_zero_of_cauchy
-- name    : bessel_eq_zero_of_cauchy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:28:59.624133+00:00
-- url     : https://prove2.me/theorems/e36dff15-38f8-5c68-a0d3-002820e127b1
-- title:
--   bessel eq zero of cauchy: bessel eq zero of cauchy
-- statement:
--   A solution of Bessel's equation with vanishing Cauchy data at an interior point vanishes.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1472-L1531
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1472-L1531

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Set Filter Topology

theorem bessel_eq_zero_of_cauchy {k : ℝ} {n : ℤ} {R : ℝ} {h h' : ℝ → ℂ}
    (hh : IsBesselSol k n R h h') {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioo 0 R) (h0 : h ρ₀ = 0)
    (h0' : h' ρ₀ = 0) : ∀ ρ ∈ Ioo 0 R, h ρ = 0 := by sorry
