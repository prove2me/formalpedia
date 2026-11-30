-- Prove2me | Theorems.hex_e7.hex_c5.Thm_helmholtz_polar_ann
-- name    : helmholtz_polar_ann
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:48.905132+00:00
-- url     : https://prove2.me/theorems/e7c5bc90-7c4b-59b2-b110-c28aedeb3303
-- title:
--   helmholtz polar ann: helmholtz polar ann
-- statement:
--   Pointwise polar form of the Helmholtz equation:
--   `ρ² ∂²_ρ g + ∂²_θ g + ρ ∂_ρ g + k² ρ² g = 0` at `z = ρ e^{iθ}`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2776-L2797
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2776-L2797

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k a b : ℝ} {ψ : ℂ → ℂ}

theorem helmholtz_polar_ann (hψ : IsHelmholtzOn k ψ (annulus a b)) {ρ : ℝ} (θ : ℝ) (hρ : |ρ| ∈ Ioo a b) :
    let z := (ρ : ℂ) * cexp (θ * I)
    let e := cexp (θ * I)
    (ρ : ℂ) ^ 2 * fderiv ℝ (fderiv ℝ ψ) z e e +
      (fderiv ℝ (fderiv ℝ ψ) z (z * I) (z * I) + fderiv ℝ ψ z (z * I * I)) +
      ρ * fderiv ℝ ψ z e + (k : ℂ) ^ 2 * (ρ : ℂ) ^ 2 * ψ z = 0 := by sorry
