-- Prove2me | Theorems.hex_f6.hex_26.Thm_MindUpload_Pilot_minimaxVarianceWithSharedBaseline
-- name    : MindUpload.Pilot.minimaxVarianceWithSharedBaseline
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-05T16:35:25.978363+00:00
-- url     : https://prove2.me/theorems/f6268934-443b-5059-86ec-fff80d6fe472
-- title:
--   Minimax seed allocation for several comparisons against a shared simulation baseline
-- statement:
--   A simulation pilot compares each condition in a finite nonempty set $S$ with the same reference condition. Assume independent runs between the reference and each experimental condition and independent repeated runs within a condition. With baseline budget $x>0$ and condition budgets $z_i>0$, the variance of comparison $i$ is modeled as $A^2/x+b_i/z_i$, with $A>0$ and $b_i>0$. The coefficients incorporate both variance per run and cost per run. In particular, the baseline contributes to every comparison even though its budget is charged just once. Let $D>0$ satisfy $D^2=\sum_{i\in S} b_i$, and let $B>0$ be the total allowed budget.
--
--   Prove that the minimum attainable worst-comparison variance under $x+\sum_{i\in S}z_i\le B$ is
--   $$\frac{(A+D)^2}{B}.$$
--   Equivalently, every common upper bound on the comparison variances is at least that large, and there is a budget allocation with all comparison variances equal to that value.
--
--   This is a continuous-budget model of the public research guide's “Separate preparation, completion and success” pilot step, which calls for budgeting all conditions and multiple seeds. It gives a benchmark for discrete seed planning, not a claim that integer allocations attain the same value or that paired common random seeds have zero covariance.
-- source:
--   https://mind-upload.com/action.html

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped BigOperators

namespace MindUpload.Pilot

theorem minimaxVarianceWithSharedBaseline {I : Type*} (S : Finset I)
    (hS : S.Nonempty) (b : I → ℝ) (hb : ∀ i ∈ S, 0 < b i)
    (A D B : ℝ) (hA : 0 < A) (hD : 0 < D) (hB : 0 < B)
    (hweights : ∑ i ∈ S, b i = D^2) :
    let m := (A+D)^2 / B
    (∀ (x M : ℝ) (z : I → ℝ), 0 < x → (∀ i ∈ S, 0 < z i) →
      x + (∑ i ∈ S, z i) ≤ B →
      (∀ i ∈ S, A^2/x + b i / z i ≤ M) → m ≤ M) ∧
    (∃ (x : ℝ) (z : I → ℝ), 0 < x ∧ (∀ i ∈ S, 0 < z i) ∧
      x + (∑ i ∈ S, z i) = B ∧ (∀ i ∈ S, A^2/x + b i / z i = m)) := by sorry

end MindUpload.Pilot
