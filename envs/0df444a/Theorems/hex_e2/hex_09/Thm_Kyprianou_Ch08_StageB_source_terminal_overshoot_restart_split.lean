-- Prove2me | Theorems.hex_e2.hex_09.Thm_Kyprianou_Ch08_StageB_source_terminal_overshoot_restart_split
-- name    : Kyprianou.Ch08.StageB.source_terminal_overshoot_restart_split
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:49:29.980402+00:00
-- url     : https://prove2.me/theorems/e2094700-82df-5cf8-b34b-ef8fa8aa4dd0
-- title:
--   Pathwise lower overshoot splits at the upper exit
-- statement:
--   For the actual source process, finite strict lower passage with overshoot at most y happens either before the strict upper exit, or after upper exit and exactly when the restarted lower overshoot from the upper barrier is at most y.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes (2006), Chapter 8, Exercise 8.12 (supporting result).

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D

open MeasureTheory Set Filter ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.source_terminal_overshoot_restart_split (Ω : Type) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (x a y : ℝ)
    (ha : 0 < a) (hxa : x ≤ a) :
    let L := tauMinus (shifted D.X x) 0
    let U := tauPlus (shifted D.X x) a
    let Z := fun (w : Ω) (t s : ℝ≥0) => D.X (t + s) w - D.X t w
    let R := fun (w : Ω) (t : ℝ≥0) =>
      tauMinus (fun s (_ : Unit) => a + Z w t s) 0 ()
    ∀ᵐ w ∂P,
      (L w ≠ ⊤ ∧ -(x + D.X ((L w).untopD 0) w) ≤ y) ↔
      (L w < U w ∧ -(x + D.X ((L w).untopD 0) w) ≤ y) ∨
        (U w < L w ∧
          R w ((U w).untopD 0) ≠ ⊤ ∧
          -(a + Z w ((U w).untopD 0) ((R w ((U w).untopD 0)).untopD 0)) ≤ y) := by sorry
