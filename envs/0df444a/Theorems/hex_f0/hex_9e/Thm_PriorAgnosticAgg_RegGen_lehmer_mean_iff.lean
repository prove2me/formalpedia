-- Prove2me | Theorems.hex_f0.hex_9e.Thm_PriorAgnosticAgg_RegGen_lehmer_mean_iff
-- name    : PriorAgnosticAgg.RegGen_lehmer_mean_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T10:09:10.241981+00:00
-- url     : https://prove2.me/theorems/f09e58c0-2afa-5812-ad30-ecd1db743473
-- title:
--   Lehmer mean $L_p$ is general-minimax iff $-1/2\le p\le1$
-- statement:
--   **Exact characterization of minimax Lehmer means.** For reports $x_1,x_2\in(0,1]$ let
--   $$L_p(x_1,x_2)=\frac{x_1^{p}+x_2^{p}}{x_1^{p-1}+x_2^{p-1}},$$
--   with the boundary values $L_p=\max(x_1,x_2)$ for $p>1$, $L_1=\frac{x_1+x_2}2$, and $L_p=0$ for $p<1$ when a report is $0$. Then, for every real $p$,
--   $$R_{\mathrm{Gen}}(L_p)=\tfrac14\quad\Longleftrightarrow\quad -\tfrac12\le p\le1 .$$
--   Here $R_{\mathrm{Gen}}$ is the worst-case expected squared regret over all binary-state information structures with unknown state values (Section 4.2), and $\tfrac14$ is its minimax value (Corollary 4.2).
--
--   The family includes the harmonic mean ($p=0$) and the arithmetic mean ($p=1$). The upper threshold is caused by the boundary: for $p>1$, $L_p(x,0)=x$ ignores the uninformative report $0$. The lower threshold $-\tfrac12$ is a second-order effect at the diagonal point $(\tfrac12,\tfrac12)$.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_lehmer_mean_iff (p : ℝ) :
    let L : ℝ → ℝ → ℝ := fun x₁ x₂ =>
      if 0 < x₁ ∧ 0 < x₂ then (x₁ ^ p + x₂ ^ p) / (x₁ ^ (p - 1) + x₂ ^ (p - 1))
      else if 1 < p then max x₁ x₂ else if p = 1 then (x₁ + x₂) / 2 else 0
    RegGen.{u} L = ((1 / 4 : ℝ) : EReal) ↔ (-1/2 ≤ p ∧ p ≤ 1) := by sorry
end PriorAgnosticAgg
