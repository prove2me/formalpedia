-- Prove2me | Theorems.hex_f0.hex_5a.Thm_hasDerivAt_fderiv_polar
-- name    : hasDerivAt_fderiv_polar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:30.767338+00:00
-- url     : https://prove2.me/theorems/f05ace41-25fd-5881-81ac-62401be9abd6
-- title:
--   has Deriv At fderiv polar: has Deriv At fderiv polar
-- statement:
--   The has Deriv At fderiv polar construction uses the has Deriv At fderiv polar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2451-L2460
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2451-L2460

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
variable {k R : ℝ} {g : ℂ → ℂ}

theorem hasDerivAt_fderiv_polar (hg : IsHelmholtzOn k g (ball 0 R)) {ρ : ℝ} (habs : |ρ| < R)
    (c : ℂ) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => fderiv ℝ g (ρ * cexp (θ * I)) (cexp (θ * I) * c))
      (fderiv ℝ (fderiv ℝ g) (ρ * cexp (θ * I)) (ρ * cexp (θ * I) * I) (cexp (θ * I) * c) +
        fderiv ℝ g (ρ * cexp (θ * I)) (cexp (θ * I) * I * c)) θ := by sorry
