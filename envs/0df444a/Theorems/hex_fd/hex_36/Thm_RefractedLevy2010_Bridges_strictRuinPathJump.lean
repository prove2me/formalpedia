-- Prove2me | Theorems.hex_fd.hex_36.Thm_RefractedLevy2010_Bridges_strictRuinPathJump
-- name    : RefractedLevy2010.Bridges.strictRuinPathJump
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T11:38:23.017122+00:00
-- url     : https://prove2.me/theorems/fd36499a-6501-5895-8d95-daeae6ae2e54
-- title:
--   A strictly negative landing before the band exit is the ruin jump
-- statement:
--   Right continuity and the strict clock definitions identify the exact exit time. Left limits of pre-exit interior values give the pre-jump state in the closed band.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.strictRuinPathJump {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω) (a : ℝ) (ha : 0 < a)
    (hr : ∀ t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (hl : ∀ t > 0, ∃ l, Tendsto (fun s => U s ω) (𝓝[<] t) (𝓝 l))
    (t : ℝ≥0) (ht : 0 < t)
    (hstop : (t : ℝ≥0∞) ≤ min (lower U 0 ω) (upper U a ω))
    (hneg : U t ω < 0) :
    lower U 0 ω = (t : ℝ≥0∞) ∧ (t : ℝ≥0∞) < upper U a ω ∧
      leftValue U t ω ∈ Icc 0 a ∧ U t ω-leftValue U t ω < 0  := by sorry
