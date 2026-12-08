-- Prove2me | Theorems.hex_ed.hex_2c.Thm_Prove2MeIndependenceRoots_instability_and_log_concavity
-- name    : Prove2MeIndependenceRoots.instability_and_log_concavity
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:46:11.67968+00:00
-- url     : https://prove2.me/theorems/ed2c97e7-2402-5db2-acf0-a86f962d0159
-- title:
--   Quantitative limsup bounds at every fixed edge density
-- statement:
--   For every 0 < p < 1 with q = 1−p, the limsup of the probability that the independence polynomial of the random labelled graph has a zero with positive real part is at least 1−exp(−q²). The limsup of the probability that the coefficient sequence is not log-concave is at least 1−exp(−q). [Original source](https://arxiv.org/abs/1802.02478) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/brown-cameron-stability/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/brown-cameron-stability/REVIEW.md)
-- source:
--   Brown–Cameron, On the Stability of Independence Polynomials, §5, Problem 2; arXiv:1709.08236v1, Conjecture 3.2, https://arxiv.org/abs/1802.02478

import Definitions.hex_3b.hex_a0.Def_Prove2MeIndependenceRoots

open Prove2MeIndependenceRoots

open scoped BigOperators

theorem Prove2MeIndependenceRoots.instability_and_log_concavity (p : ℝ) (hp : 0 < p) (hp' : p < 1) :
    1 - Real.exp (-(1-p)^2) ≤ Filter.limsup (fun n : ℕ =>
      eventProbability n p HasPositiveRealPartRoot) Filter.atTop ∧
    1 - Real.exp (-(1-p)) ≤ Filter.limsup (fun n : ℕ =>
      eventProbability n p FailsLogConcavity) Filter.atTop := by sorry
