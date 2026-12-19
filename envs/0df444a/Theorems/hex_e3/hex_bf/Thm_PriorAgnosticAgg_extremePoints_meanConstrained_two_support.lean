-- Prove2me | Theorems.hex_e3.hex_bf.Thm_PriorAgnosticAgg_extremePoints_meanConstrained_two_support
-- name    : PriorAgnosticAgg.extremePoints_meanConstrained_two_support
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:24:04.454163+00:00
-- url     : https://prove2.me/theorems/e3bf3ec1-fd37-5f87-bb7c-904b3fe8552b
-- title:
--   Extreme points of mean-$\lambda$ laws on $[0,1]$ are supported on at most two points
-- statement:
--   Fix $\lambda\in\mathbb R$ and let
--   $$K(\lambda)=\Big\{P\text{ probability measure on }[0,1]\;:\;\int_0^1 p\,P(dp)=\lambda\Big\}$$
--   be the convex set of probability measures on $[0,1]$ with mean $\lambda$. Every extreme point of $K(\lambda)$ is supported on at most two points: if $P\in K(\lambda)$ cannot be written as $P=aP_1+bP_2$ with $a,b>0$, $a+b=1$, $P_1,P_2\in K(\lambda)$ and $P_1\neq P$, then there are $x,y\in[0,1]$ with $P(\{x,y\})=1$.
--
--   This is the fact invoked in the proof of Eqn. (6) (Lemma 3.3): a linear functional of the forecast distribution of one expert attains its supremum over $K(\lambda)$ on measures supported on at most two points, which reduces the worst-case regret to binary signals.
--
--   **Formalization Note** Measures form a cone, so extreme points are taken with respect to convex combinations with weights in $\mathbb R_{\ge0}$ (Mathlib's `Set.extremePoints ℝ≥0`); "supported on $[0,1]$" is $P([0,1]^{c})=0$ and the conclusion is $P(\{a,b\}^{c})=0$.
-- source:
--   arXiv:2604.24517v2, proof of Lemma 3.3 / Eqn. (6), pp. 10-11: 'every extreme point of the set K(lambda_2) must be supported on at most two points'

import Mathlib

open MeasureTheory Set
open scoped NNReal ENNReal

namespace PriorAgnosticAgg
theorem extremePoints_meanConstrained_two_support (lam : ℝ) (P : Measure ℝ)
    (hP : P ∈ Set.extremePoints ℝ≥0
      {Q : Measure ℝ | IsProbabilityMeasure Q ∧ Q (Set.Icc (0:ℝ) 1)ᶜ = 0 ∧ ∫ x, x ∂Q = lam}) :
    ∃ a b : ℝ, P {a, b}ᶜ = 0 := by sorry
end PriorAgnosticAgg
