-- Prove2me | Theorems.hex_fe.hex_3b.Thm_RefractedLevy2010_Bridges_exitValueMinSplit
-- name    : RefractedLevy2010.Bridges.exitValueMinSplit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:45:39.810976+00:00
-- url     : https://prove2.me/theorems/fe3b2ff5-39f7-5912-b20c-f67390099199
-- title:
--   Split the discounted first-exit value at the earlier clock
-- statement:
--   Split pointwise by clock order. Any equal clocks are infinite, where both exit rewards vanish.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal Classical
noncomputable section

theorem RefractedLevy2010.Bridges.exitValueMinSplit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (q : ℝ) (hq : 0 ≤ q) (S T : Ω → ℝ≥0∞) (hS : Measurable S) (hT : Measurable T)
    (htie : ∀ᵐ ω ∂P, S ω = T ω → T ω = ⊤) :
    exitValue P q (fun ω => min (S ω) (T ω)) univ =
      exitValue P q S {ω | S ω < T ω} + exitValue P q T {ω | T ω < S ω}  := by sorry
