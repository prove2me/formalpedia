-- Prove2me | Theorems.hex_fb.hex_8d.Thm_AutobidInapprox_dominated_never_wins_approx
-- name    : AutobidInapprox.dominated_never_wins_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T22:24:36.098768+00:00
-- url     : https://prove2.me/theorems/fb8d9a2e-36e4-5ecb-834b-ff06c19f53e3
-- title:
--   Dominated autobidders never win under $\beta$-approximate equilibria: $Mv_{ij}<(1-\beta)v_{i'j}\Rightarrow x_{ij}=0$
-- statement:
--   Lemma 3.7 (conservative extensions) needs a precondition that holds "no matter the choice of multipliers": autobidders of one subsystem never obtain a positive fraction of an item of another subsystem. Throughout the reduction this is guaranteed by value dominance. For example, on p. 14: "This guarantees that it is always the edge autobidder that secures that item—maintaining the basic invariance required by Lemma 3.7." This theorem is the general dominance criterion for **approximate** autobidding equilibria (Definition 2.5, Remark 2.7).
--
--   Let $I$ be an instance with multiplier cap $M$, let $i,i'$ be autobidders and $j$ an item, and suppose
--
--   $$
--   v_{ij}\ge0\qquad\text{and}\qquad M\,v_{ij}<(1-\beta)\,v_{i'j}.
--   $$
--
--   Then in every $\beta$-approximate autobidding equilibrium $(m,x)$, autobidder $i$ obtains no part of item $j$: $x_{ij}=0$.
--
--   Typical uses:
--
--   - an input autobidder valuing a gadget item at $1/(2M)$ against an output valuing it at $\tfrac12+\epsilon$, which needs $\tfrac12<(1-\beta)(\tfrac12+\epsilon)$;
--   - the label autobidders valuing the edge item at $1/M$ against the edge autobidder's $1+\epsilon$, which needs $1<(1-\beta)(1+\epsilon)$.
--
--   In each case the dominated autobidder can be ignored on that item, which is what allows gadgets to be analysed separately.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Lemma 3.7 and its precondition (p. 13), the edge-autobidder invariance (p. 14); Definition 2.5 (p. 9) and Remark 2.7 (p. 10)

import Mathlib
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Dominated autobidders never win, under approximate equilibria** (arXiv:2602.09110v1,
Lemma 3.7 and its precondition "every autobidder `i ∈ N` never obtains a positive fraction of an
item in `S′ ∖ S` ... no matter the choice of multipliers", p. 13; used e.g. for the edge item, p. 14:
"it is always the edge autobidder that secures that item—maintaining the basic invariance required
by Lemma 3.7"; Definition 2.5 and Remark 2.7). If `0 ≤ v_{ij}` and `M v_{ij} < (1 − β) v_{i′j}` for
some autobidder `i′`, then in every `β`-approximate autobidding equilibrium `x_{ij} = 0`. -/
theorem dominated_never_wins_approx {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (β : ℝ) (i i' : N) (j : S) (hv : 0 ≤ I.val i j)
    (hdom : I.M * I.val i j < (1 - β) * I.val i' j)
    (m : N → ℝ) (x : N → S → ℝ) (h : I.IsApproxEquilibrium β m x) : x i j = 0 := by
  sorry

end AutobidInapprox
