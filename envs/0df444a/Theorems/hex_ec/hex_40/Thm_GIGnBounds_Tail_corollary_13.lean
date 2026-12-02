-- Prove2me | Theorems.hex_ec.hex_40.Thm_GIGnBounds_Tail_corollary_13
-- name    : GIGnBounds.Tail.corollary_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:40:26.120982+00:00
-- url     : https://prove2.me/theorems/ec405431-867e-51c0-b710-7d14af10d21e
-- title:
--   Central moments of the equilibrium renewal process: $\mathbb E|N_e(t)-t|^r = O(t^{r/2})$ for $t\ge1$
-- statement:
--   **Central moments of an equilibrium renewal process for $t\ge 1$ (Corollary 13 of Li–Goldberg).**
--
--   Let $S$ be a nonnegative random variable with $\mathbb E[S]=1$, and suppose $\mathbb E[S^r]<\infty$ for some $r\ge 2$. Let $N_e(t)$ be the equilibrium (stationary) renewal counting process with inter-renewal law $S$: the first renewal occurs after a time $S_e$ drawn from the equilibrium distribution with density $\mathbb P(S>z)/\mathbb E[S]$ on $(0,\infty)$, and the later renewals are separated by independent copies $S_0,S_1,\dots$ of $S$, so that
--   $$N_e(t)=\#\Big\{k\ge 0:\ S_e+\sum_{j<k}S_j\le t\Big\}.$$
--   Then for every $t\ge 1$,
--   $$
--   \mathbb E\big[|N_e(t)-t|^r\big]\;\le\;\Big(0.76\,(\mathbb E[S^2]+1)^r\,240^r\,r^{1.5r}\;+\;0.21\,(\mathbb E[S^2]+1)\,120^r\,r^r\,(\mathbb E[S^r]+1)\Big)\,t^{r/2}.
--   $$
--
--   This is the single-server input to Lemma 5 of the paper: combined with the Marcinkiewicz–Zygmund-type bound for sums of independent centred variables (Lemma 26), it controls the $r$-th central moment of the superposition of $n$ independent equilibrium renewal processes for $t\ge 1$.
--
--   **Formalization Note** The service-time law is a probability measure `μS` on $\mathbb R$ satisfying `IsTimeLaw` (no mass on $(-\infty,0)$, integrable, positive mean) with `mean μS = 1`; moments are written as integrals against `μS`, with $\mathbb E[S^r]<\infty$ stated as a finite lower Lebesgue integral. The randomness is a family `Y : Option ℕ → Ω → ℝ` of independent variables with `Y none` $\sim$ `eqLaw μS` (the equilibrium law) and `Y (some j)` $\sim$ `μS`; `eqCount` is the platform's equilibrium counting function. The left side is a lower Lebesgue integral of $|N_e(t)-t|^r$.
-- source:
--   Li–Goldberg, Simple and explicit bounds for multi-server queues with 1/(1−ρ) scaling, arXiv:1706.04628v3, p. 75, Corollary 13 (used in the proof of Lemma 5, p. 77)

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail

theorem corollary_13 (μS : Measure ℝ) [IsProbabilityMeasure μS] (hS : IsTimeLaw μS)
    (hS1 : mean μS = 1) (r : ℝ) (hr : 2 ≤ r) (hSr : ∫⁻ x, ENNReal.ofReal (x ^ r) ∂μS < ⊤)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Option ℕ → Ω → ℝ) (hY : ∀ o, Measurable (Y o)) (hind : iIndepFun Y P)
    (h0 : P.map (Y none) = eqLaw μS) (h1 : ∀ j, P.map (Y (some j)) = μS)
    (t : ℝ) (ht : 1 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (|(eqCount (Y none ω) (fun j => Y (some j) ω) t : ℝ) - t| ^ r) ∂P ≤
      ENNReal.ofReal ((76 / 100 * (∫ x, x ^ 2 ∂μS + 1) ^ r * (240 : ℝ) ^ r * r ^ ((3 : ℝ) / 2 * r) +
        21 / 100 * (∫ x, x ^ 2 ∂μS + 1) * (120 : ℝ) ^ r * r ^ r * (∫ x, x ^ r ∂μS + 1)) *
          t ^ (r / 2)) := by sorry

end GIGnBounds.Tail
