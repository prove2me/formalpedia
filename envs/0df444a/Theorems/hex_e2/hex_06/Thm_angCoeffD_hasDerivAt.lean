-- Prove2me | Theorems.hex_e2.hex_06.Thm_angCoeffD_hasDerivAt
-- name    : angCoeffD_hasDerivAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:14.344134+00:00
-- url     : https://prove2.me/theorems/e206caa0-36a7-5525-8620-882b26ea2f63
-- title:
--   ang Coeff D has Deriv At: ang Coeff D has Deriv At
-- statement:
--   The ang Coeff D has Deriv At construction uses the ang Coeff D has Deriv At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1748-L1772
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L1748-L1772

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

theorem angCoeffD_hasDerivAt (hψ : IsHelmholtzOn k ψ (ball 0 R)) (n : ℤ) {ρ : ℝ}
    (hρ : ρ ∈ Ioo 0 R) : HasDerivAt (angCoeffD ψ n) (angCoeffD2 ψ n ρ) ρ := by sorry
