-- Prove2me | Theorems.hex_f4.hex_b6.Thm_AutobidInapprox_corollary_1_3_trivial_large_eps
-- name    : AutobidInapprox.corollary_1_3_trivial_large_eps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:36:01.360896+00:00
-- url     : https://prove2.me/theorems/f4b6a56c-f3e9-551e-aa5d-0d58780ea4c4
-- title:
--   Corollary 1.3 is sharp: non-trivial equilibria for $\varepsilon>1$
-- statement:
--   Let $I$ be a plain autobidding instance: second-price auctions, return-on-spend constraints with $\tau_i=1$, no budgets, no reserve prices, nonnegative values, multiplier cap $M\ge 1$ and at least one autobidder. Write
--
--   $$
--   W_{\min}(I)=\inf\{\mathrm{LWel}(x) : (m,x)\text{ is an autobidding equilibrium of } I\}
--   $$
--
--   for the lowest equilibrium welfare and $\mathrm{OPT}(I)=\sup_{x^*}\mathrm{LWel}(x^*)$ for the optimal welfare. Then for every $\varepsilon>1$,
--
--   $$
--   \exists\,(m,x)\ \text{equilibrium with}\ \mathrm{LWel}(x)\ \ge\ (1+\varepsilon)\,W_{\min}(I)
--   \quad\Longleftrightarrow\quad \mathrm{OPT}(I)=0 .
--   $$
--
--   So for $\varepsilon>1$ the problem of Corollary 1.3, deciding whether an $\varepsilon$-non-trivial equilibrium exists, is trivial: the answer is yes exactly when the optimal welfare is $0$, that is, when every value is $0$. Together with the NP-hardness for every $\varepsilon\in(0,1)$ (Corollary 1.3), this shows that the price-of-anarchy bound $2$ (Proposition 2.6) marks the exact threshold, in the same way as the paper's remark that Theorem 1.2 becomes trivial at $\varepsilon=0$.
--
--   **Formalization Note** The lowest equilibrium welfare is the infimum `sInf` of the set of equilibrium welfares; existence of an equilibrium is Proposition 2.4.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, Corollary 1.3, p. 5; tightness remark after Theorem 1.2, p. 2; Propositions 2.4 and 2.6, pp. 8-9

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Corollary 1.3 is sharp at `ε = 1`** (arXiv:2602.09110v1, p. 5, Corollary 1.3, with
Propositions 2.4 and 2.6). On a plain instance with at least one autobidder, for every `ε > 1` an
autobidding equilibrium whose welfare is at least `1 + ε` times the lowest equilibrium welfare
exists if and only if the optimal welfare is `0`. -/
theorem corollary_1_3_trivial_large_eps {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (ε : ℝ) (hε : 1 < ε) :
    (∃ m x, I.IsEquilibrium m x ∧
      (1 + ε) * sInf {v | ∃ m' x', I.IsEquilibrium m' x' ∧ v = I.welfare x'} ≤ I.welfare x) ↔
      I.optAllocWelfare = 0 := by sorry

end AutobidInapprox
