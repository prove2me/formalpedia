-- Prove2me | Theorems.hex_e6.hex_1b.Thm_logHolo_analytic
-- name    : logHolo_analytic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:06:42.740172+00:00
-- url     : https://prove2.me/theorems/e61bc124-e0c5-5197-b6f7-c621561e1ede
-- title:
--   log Holo analytic: log Holo analytic
-- statement:
--   The log Holo analytic construction uses the log Holo analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5709-L5713
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainMiddle.lean#L5709-L5713

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}

theorem logHolo_analytic (hG : Integrable G) (ha : Measurable a) (hA : ∀ η, ‖a η‖ ≤ A)
    (hrA : r * A < 1) {w : ℂ} (hw : w ∈ ball c r) : AnalyticAt ℂ (logHoloC G a c) w := by sorry
