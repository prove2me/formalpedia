-- Prove2me | Theorems.hex_eb.hex_b3.Thm_Kyprianou_Ch08_StageB_akpWeakDrawdownClock_tendsto_reflectedSupExit
-- name    : Kyprianou.Ch08.StageB.akpWeakDrawdownClock_tendsto_reflectedSupExit
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T10:52:41.283951+00:00
-- url     : https://prove2.me/theorems/ebb34989-9a03-54cb-bdd0-e0ae7a4fbd2a
-- title:
--   Convergence from weak AKP drawdown clocks to the strict Chapter 8 clock
-- statement:
--   For a bounded-on-compact-time real path starting at zero, the weak drawdown clocks of Avram–Kyprianou–Pistorius at barriers tending to the Chapter 8 barrier from above converge to the strict Chapter 8 clock. The approximating sequence need not be monotone.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes with Applications (2006), Chapter 8, Theorem 8.10(i) (supporting lemma).

import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_0a.hex_89.Thm_Kyprianou_Ch08_StageB_akpWeakDrawdownClocks_inf_eq_reflectedSupExit
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.Order.Basic

open Filter Set
open scoped Topology NNReal ENNReal

open Kyprianou.Ch08 Kyprianou.Ch08.StageB

/-- An arbitrary right approximation of the Chapter 8 barrier by AKP barriers
    converges in the extended half-line of stopping times. -/

theorem Kyprianou.Ch08.StageB.akpWeakDrawdownClock_tendsto_reflectedSupExit {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (ω : Ω) (x a : ℝ)
    (hx : 0 ≤ x) (hxa : x ≤ a) (hzero : X 0 ω = 0)
    (hbounded : ∀ t : ℝ≥0, BddAbove {y : ℝ | ∃ u : ℝ≥0, u ≤ t ∧ y = X u ω})
    (e : ℕ → ℝ) (he : ∀ n, 0 < e n) (helim : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => (Avram2004.Exit.tau x 0 X (a + e n) ω : ℝ≥0∞)) atTop
      (nhds (X := ℝ≥0∞) (reflectedSupExit X x a ω)) := by sorry
