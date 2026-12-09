-- Prove2me | Theorems.hex_f5.hex_a1.Thm_Renaud2019_Parisian_Bridges_m4RecoveredGridClockLimit
-- name    : Renaud2019.Parisian.Bridges.m4RecoveredGridClockLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:56:39.97723+00:00
-- url     : https://prove2.me/theorems/f5a1db2c-33a0-5e3e-b54a-a9101cbb8924
-- title:
--   Capped-grid paid levels converge after recovery
-- statement:
--   Approximate the shifted paid-level clock on dyadic nodes, then add the absolute recovery time.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_37.hex_1c.Thm_Renaud2019_Parisian_Bridges_m4GreedyGridClockLimit
import Theorems.hex_91.hex_c6.Thm_Renaud2019_Parisian_Bridges_m4FiniteGridClockTruncationLimit
import Theorems.hex_8c.hex_9d.Thm_Renaud2019_Parisian_Bridges_m4ShiftedPaidLevelInverse
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

open Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- After recovery, the finitely truncated greedy dyadic payment times
converge in absolute calendar time to the genuine policy's times. -/

theorem Renaud2019.Parisian.Bridges.m4RecoveredGridClockLimit (A R : ℝ≥0 → ℝ) (s : ℝ≥0) (hA : Monotone A) (hA0 : 0 ≤ A 0)
    (hR : ∀ t, ContinuousWithinAt R (Ici t) t)
    (hZero : ∀ t < s, A t = 0)
    (hFinance : ∀ t y, 0 ≤ y → y < A t → ∃ u ≤ t, y < A u ∧ y < R u)
    (N : ℕ → ℕ)
    (hCover : ∀ b : ℝ≥0∞, b < ⊤ → ∀ᶠ n in atTop, ∀ k : ℕ,
      (((k:ℝ≥0)/(2:ℝ≥0)^n:ℝ≥0):ℝ≥0∞) < b → k < N n)
    (y : ℝ) (hy : 0 ≤ y) :
    let g (n k : ℕ) : ℝ≥0 := (k:ℝ≥0)/(2:ℝ≥0)^n
    let B (n : ℕ) : ℕ → ℝ := Nat.rec (max 0 (min (A s) (R s)))
      (fun k a => max a (min (A (s+g n (k+1))) (R (s+g n (k+1)))))
    Tendsto (fun n => ⨅ (k : ℕ) (_ : k < N n ∧ y < B n k), ((s+g n k:ℝ≥0):ℝ≥0∞))
      atTop (𝓝 (⨅ (t : ℝ≥0) (_ : y < A t), (t:ℝ≥0∞))) := by sorry
