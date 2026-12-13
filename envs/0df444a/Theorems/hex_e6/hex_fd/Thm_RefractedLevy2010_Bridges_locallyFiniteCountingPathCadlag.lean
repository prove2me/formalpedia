-- Prove2me | Theorems.hex_e6.hex_fd.Thm_RefractedLevy2010_Bridges_locallyFiniteCountingPathCadlag
-- name    : RefractedLevy2010.Bridges.locallyFiniteCountingPathCadlag
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:59:32.984511+00:00
-- url     : https://prove2.me/theorems/e6fd629f-ecf8-521f-8f71-6a8cbcd70dff
-- title:
--   Locally finite cumulative count paths are cadlag
-- statement:
--   Locally finite cumulative count paths are cadlag.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_ce.hex_24.Def_BellWilliams2001_ThresholdPolicy_Paths

open MeasureTheory Set Filter BellWilliams2001.ThresholdPolicy
open scoped Topology ENNReal
noncomputable section

theorem RefractedLevy2010.Bridges.locallyFiniteCountingPathCadlag (μ : Measure ℝ) (hfin : ∀ t : ℝ, μ (Ioc 0 t) < ⊤) :
    IsCadlag (fun t => (μ (Ioc 0 t)).toReal)  := by sorry
