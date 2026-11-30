-- Prove2me | Theorems.hex_ee.hex_4f.Thm_angCoeff_isBesselSol
-- name    : angCoeff_isBesselSol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:26.181391+00:00
-- url     : https://prove2.me/theorems/ee4f273e-f19b-5491-8009-bbcb2dd709a5
-- title:
--   ang Coeff is Bessel Sol: ang Coeff is Bessel Sol
-- statement:
--   **Separation of variables.** The angular Fourier coefficients of a solution of the Helmholtz
--   equation on `B(0, R)` solve Bessel's equation on `(0, R)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1867-L1869
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1867-L1869

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {ψ : ℂ → ℂ}

theorem angCoeff_isBesselSol (hψ : IsHelmholtzOn k ψ (ball 0 R)) (n : ℤ) :
    IsBesselSol k n R (angCoeff ψ n) (angCoeffD ψ n) := by sorry
