-- Prove2me | Theorems.hex_ee.hex_7f.Thm_Kyprianou_Ch10_Exercise102Repair_unbounded_conditioned_density_escapes
-- name    : Kyprianou.Ch10.Exercise102Repair.unbounded_conditioned_density_escapes
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T01:34:09.58064+00:00
-- url     : https://prove2.me/theorems/ee7fb1da-cdba-52d7-a109-8a6a178a6e55
-- title:
--   An unbounded finite-history density escapes every finite level
-- statement:
--   A path that keeps returning below a fixed level after arbitrarily high observations belongs to events with probabilities tending to zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Data.ENNReal.Inv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

theorem Kyprianou.Ch10.Exercise102Repair.unbounded_conditioned_density_escapes
    {Ω ι : Type*} [m : MeasurableSpace Ω] [LinearOrder ι] [Countable ι]
    (P Q : Measure Ω) (past : ι → MeasurableSpace Ω) (hp : Monotone past)
    (hm : ∀ i, past i ≤ m) (D : ι → Ω → ℝ≥0∞)
    (hD : ∀ i, Measurable[past i] (D i))
    (hr : ∀ i (B : Set Ω), MeasurableSet[past i] B →
      Q B = ∫⁻ w in B, D i w ∂P)
    (hQ : Q univ ≤ 1)
    (hUnbounded : ∀ᵐ w ∂Q, ∀ n : ℕ, ∃ i : ι, (n : ℝ≥0∞) ≤ D i w) :
    ∀ᵐ w ∂Q, ∀ b : ℕ, ∃ i : ι, ∀ j : ι, i ≤ j → (b : ℝ≥0∞) < D j w := by sorry
