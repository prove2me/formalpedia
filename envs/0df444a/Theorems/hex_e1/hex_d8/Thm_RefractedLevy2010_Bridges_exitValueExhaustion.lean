-- Prove2me | Theorems.hex_e1.hex_d8.Thm_RefractedLevy2010_Bridges_exitValueExhaustion
-- name    : RefractedLevy2010.Bridges.exitValueExhaustion
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T13:26:22.898939+00:00
-- url     : https://prove2.me/theorems/e1d8f3bf-0ac4-5015-9862-3626ed96c171
-- title:
--   Discounted exit payoff under monotone exhaustion of the other boundary
-- statement:
--   Every finite upper exit is eventually before the exhausted boundary; bounded dominated convergence preserves the exact payoff.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped ENNReal Topology Classical
noncomputable section

theorem RefractedLevy2010.Bridges.exitValueExhaustion {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (q : ℝ) (hq : 0 ≤ q) (T : Ω → ℝ≥0∞) (hT : Measurable T)
    (Kn : ℕ → Ω → ℝ≥0∞) (hKn : ∀ n, Measurable (Kn n)) (hMon : Monotone Kn)
    (hTop : ∀ ω, (⨆ n, Kn n ω) = ⊤) :
    Tendsto (fun n => exitValue P q T {ω | T ω < Kn n ω}) atTop
      (𝓝 (exitValue P q T Set.univ))  := by sorry
