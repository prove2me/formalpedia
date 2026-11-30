-- Prove2me | Theorems.hex_dd.hex_f6.Thm_fourierCoeffOn_eq_cf
-- name    : fourierCoeffOn_eq_cf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:43.984694+00:00
-- url     : https://prove2.me/theorems/ddf660e8-432b-5498-911a-85a4ab8812d7
-- title:
--   fourier Coeff On eq cf: fourier Coeff On eq cf
-- statement:
--   The fourier Coeff On eq cf construction uses the fourier Coeff On eq cf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2169-L2181
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L2169-L2181

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem fourierCoeffOn_eq_cf (f : ℝ → ℂ) (m : ℤ) :
    fourierCoeffOn Real.two_pi_pos f m = cf f m := by sorry
