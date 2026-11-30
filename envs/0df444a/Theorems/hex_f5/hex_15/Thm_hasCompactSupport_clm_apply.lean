-- Prove2me | Theorems.hex_f5.hex_15.Thm_hasCompactSupport_clm_apply
-- name    : hasCompactSupport_clm_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:33.665171+00:00
-- url     : https://prove2.me/theorems/f5154ffd-77e1-5910-b208-e605fc7bf593
-- title:
--   has Compact Support clm apply: has Compact Support clm apply
-- statement:
--   The has Compact Support clm apply construction uses the has Compact Support clm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3611-L3613
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L3611-L3613

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Manifold ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology

theorem hasCompactSupport_clm_apply {L : ℂ → ℂ →L[ℝ] ℂ} (h : HasCompactSupport L) (v : ℂ) :
    HasCompactSupport fun x => L x v := by sorry
