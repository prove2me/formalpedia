-- Prove2me | Theorems.hex_eb.hex_95.Thm_integrableOn_ball_log_norm
-- name    : integrableOn_ball_log_norm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:52:21.019458+00:00
-- url     : https://prove2.me/theorems/eb951f6c-51fc-56df-b2b7-20582cde9695
-- title:
--   integrable On ball log norm: integrable On ball log norm
-- statement:
--   The integrable On ball log norm construction uses the integrable On ball log norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5017-L5019
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5017-L5019

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology

theorem integrableOn_ball_log_norm (R : ℝ) :
    IntegrableOn (fun y : ℂ => Real.log ‖y‖) (ball 0 R) := by sorry
