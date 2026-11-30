-- Prove2me | Theorems.hex_f2.hex_ff.Thm_integral_sq_le_of_eLpNorm_le
-- name    : integral_sq_le_of_eLpNorm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:14:30.903392+00:00
-- url     : https://prove2.me/theorems/f2ffbbc4-112c-56d0-96cd-de3eec0f01d5
-- title:
--   integral sq le of e Lp Norm le: integral sq le of e Lp Norm le
-- statement:
--   The integral sq le of e Lp Norm le construction uses the integral sq le of e Lp Norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L16-L28
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L16-L28

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace

theorem integral_sq_le_of_eLpNorm_le {h : ℂ → ℝ} (hh : MemLp h 2 (volume.restrict (ball (0 : ℂ) 1))) {ε : ℝ} (hε : 0 ≤ ε)
    (H : eLpNorm h 2 (volume.restrict (ball (0 : ℂ) 1)) ≤ ENNReal.ofReal ε) : ∫ x in ball (0 : ℂ) 1, h x ^ 2 ≤ ε ^ 2 := by sorry
