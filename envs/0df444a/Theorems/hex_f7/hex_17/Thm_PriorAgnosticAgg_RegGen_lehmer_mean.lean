-- Prove2me | Theorems.hex_f7.hex_17.Thm_PriorAgnosticAgg_RegGen_lehmer_mean
-- name    : PriorAgnosticAgg.RegGen_lehmer_mean
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:45:31.554066+00:00
-- url     : https://prove2.me/theorems/f717e5a1-f415-5a52-858b-49c088e1e6d4
-- title:
--   Lehmer means $L_p$: minimax for $0\le p\le1$, not for $p>1$ or $p\le-1$
-- statement:
--   **Lehmer means on general information structures.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case regret of an aggregation function over all binary-state information structures (Section 4.2 of the source), whose minimax value is $\tfrac14$ (Corollary 4.2). For a real exponent $p$, the Lehmer mean of the reports is
--   $$L_p(x_1,x_2)=\frac{x_1^{\,p}+x_2^{\,p}}{x_1^{\,p-1}+x_2^{\,p-1}}\qquad(x_1,x_2>0).$$
--   When a report is $0$ we use the continuous boundary values: $\max(x_1,x_2)$ if $p>1$, $\tfrac{x_1+x_2}{2}$ if $p=1$, and $0$ if $p<1$. Special cases are $L_0$, the harmonic mean, $L_{1/2}$, the geometric mean, and $L_1$, the arithmetic mean.
--
--   1. If $0\le p\le1$, then $R_{\mathrm{Gen}}(L_p)=\tfrac14$.
--   2. If $p>1$, then $R_{\mathrm{Gen}}(L_p)>\tfrac14$.
--   3. If $p\le-1$, then $R_{\mathrm{Gen}}(L_p)>\tfrac14$.
--
--   Unlike the power means, whose minimax window is $[-2,4]$, Lehmer means fail for every $p>1$. The reason is that $L_p(x,0)=x$: when one expert reports $0$, the aggregator follows the other expert entirely. Numerically $R_{\mathrm{Gen}}(L_p)=\tfrac14$ on $[-\tfrac12,1]$, and a second-order expansion at reports $\tfrac12\pm\varepsilon$ suggests $-\tfrac12$ is the exact lower cutoff. The range $-1<p<0$ is left open here.
--
--   **Formalization Note.** $L_p$ is written inline as a `let`-bound `if`-expression; Lean's `x ^ p` is `Real.rpow`.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_lehmer_mean (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    (0 ≤ p → p ≤ 1 → RegGen.{u} L = ((1 / 4 : ℝ) : EReal)) ∧
    (1 < p → ((1 / 4 : ℝ) : EReal) < RegGen.{u} L) ∧
    (p ≤ -1 → ((1 / 4 : ℝ) : EReal) < RegGen.{u} L) := by sorry
end PriorAgnosticAgg
