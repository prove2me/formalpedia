-- Prove2me | Theorems.hex_dd.hex_82.Thm_Kyprianou_Ch07_Bridges_fellerIntegratedTruncationBounds
-- name    : Kyprianou.Ch07.Bridges.fellerIntegratedTruncationBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:13:45.32886+00:00
-- url     : https://prove2.me/theorems/dd82fb31-fe00-5098-9588-6a7d8eaf4d7f
-- title:
--   Feller integrated truncated first and second moment estimates
-- statement:
--   Integrate the pointwise truncation bounds. The count of earlier exceedances has finite integral by Tonelli and summability of the tails. This gives an integrable dominator for the scaled first moments and bounds the sum of the second moments. The normaliser divided by the index tends to infinity, so the scaled truncated ratio tends pointwise to zero; dominated convergence gives convergence of its integral.
-- source:
--   Feller (1946), generalised strong law; dominated convergence and Tonelli.

import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.fellerIntegratedTruncationBounds (F : Measure Real) [IsProbabilityMeasure F]
    (a : Nat → Real) (ha : ∀ n, 0 < a n)
    (hr : Monotone (fun n => a n / ((n:Real)+1)))
    (hat : Tendsto a atTop atTop)
    (hRate : Tendsto (fun n => a n / ((n:Real)+1)) atTop atTop)
    (hNon : ∀ᵐ x ∂F, 0 ≤ x)
    (hTail : (∑' n : Nat,F (Ioi (a n))) < ⊤) :
    let f (n : Nat) (x : Real) := if x ≤ a n then x/a n else 0
    Tendsto (fun n : Nat => ∫⁻ x,ENNReal.ofReal (((n:Real)+1)*f n x) ∂F)
      atTop (nhds 0) ∧
    (∑' n : Nat,∫⁻ x,ENNReal.ofReal ((f n x)^2) ∂F) < ⊤ := by
  sorry
