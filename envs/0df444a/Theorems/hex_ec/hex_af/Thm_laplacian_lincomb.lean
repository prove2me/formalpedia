-- Prove2me | Theorems.hex_ec.hex_af.Thm_laplacian_lincomb
-- name    : laplacian_lincomb
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:07:45.844987+00:00
-- url     : https://prove2.me/theorems/ecaf141e-5815-559e-a958-dabcc778b760
-- title:
--   laplacian lincomb: laplacian lincomb
-- statement:
--   The laplacian lincomb construction uses the laplacian lincomb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6242-L6253
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L6242-L6253

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
variable {F : ℂ → ℝ} {M ρ : ℝ}

theorem laplacian_lincomb {f g : ℂ → ℝ} {w : ℂ} (a b : ℝ) (hf : ContDiffAt ℝ 2 f w)
    (hg : ContDiffAt ℝ 2 g w) :
    Laplacian.laplacian (fun x => a * f x + b * g x) w =
      a * Laplacian.laplacian f w + b * Laplacian.laplacian g w := by sorry
