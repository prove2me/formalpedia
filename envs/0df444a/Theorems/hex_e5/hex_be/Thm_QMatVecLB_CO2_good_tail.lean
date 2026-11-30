-- Prove2me | Theorems.hex_e5.hex_be.Thm_QMatVecLB_CO2_good_tail
-- name    : QMatVecLB.CO2.good_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:51:33.409307+00:00
-- url     : https://prove2.me/theorems/e5bec20a-126d-53d1-8502-946a21c20aec
-- title:
--   Gaussian matrices are well conditioned with high probability
-- statement:
--   For every $n$ the set $\mathcal G_n$ of $n\times n$ matrices with
--   $$\|A\|_F^2\le 2n^2\quad\text{and}\quad \|y\|^2\le n^{12}\,\|A^{\mathsf T}y\|^2\ \ (\forall y\in\mathbb R^n)$$
--   is measurable. Moreover there is a constant $C$ such that, for every $n\ge1$, an $n\times n$ matrix $A$ with independent $N(0,1)$ entries satisfies
--   $$\Pr[A\notin\mathcal G_n]\le \frac{C}{n^{5}} .$$
--
--   The first condition is a Frobenius-norm concentration bound. The second says $\sigma_{\min}(A)\ge n^{-6}$; it follows from a small-ball estimate for the smallest singular value.
-- source:
--   Childs, Quantum lower bounds for convex optimization and real matrix-vector query problems (STOC 2027 submission 252), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/252.pdf, Lemma 6.5 (bounds on extreme singular values of Gaussian matrices)

import Mathlib
import Definitions.hex_7e.hex_08.Def_QMatVecLB_CO2_Core

open MeasureTheory ProbabilityTheory QMatVecLB.ConvexOpt
open scoped BigOperators Matrix
set_option autoImplicit false

namespace QMatVecLB.CO2

theorem good_tail :
    (∀ n : ℕ, MeasurableSet (goodSet n)) ∧
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (gaussMat n (goodSet n)ᶜ).toReal ≤ C / (n : ℝ) ^ 5 := by sorry

end QMatVecLB.CO2
