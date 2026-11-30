-- Prove2me | Theorems.hex_dc.hex_ce.Thm_continuousOn_dAng_uncurry
-- name    : continuousOn_dAng_uncurry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:59:18.635768+00:00
-- url     : https://prove2.me/theorems/dcce7ebb-cc97-5bda-8ff3-ba0043fa82c0
-- title:
--   continuous On d Ang uncurry: continuous On d Ang uncurry
-- statement:
--   The continuous On d Ang uncurry construction uses the continuous On d Ang uncurry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1479-L1482
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L1479-L1482

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)

theorem continuousOn_dAng_uncurry (hG : DifferentiableOn ℂ G (ball 0 1)) {b : ℝ} (hb : b < 1) :
    ContinuousOn (fun p : ℝ × ℝ => dAng G p.1 p.2) (Icc 0 b ×ˢ univ) := by sorry
