-- Prove2me | Theorems.hex_f1.hex_7d.Thm_GPhNGIDiffusion_OccupationCLT_harris_contraction
-- name    : GPhNGIDiffusion.OccupationCLT.harris_contraction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:10:03.59282+00:00
-- url     : https://prove2.me/theorems/f17d9a6a-c55b-58b6-a979-51648feca397
-- title:
--   Harris' theorem (Hairer–Mattingly): weighted contraction $|||\kappa\varphi|||_\beta\le\bar\alpha\,|||\varphi|||_\beta$
-- statement:
--   Let $\kappa$ be a Markov kernel on a measurable space $S$ (each $\kappa(x)$ a probability measure), and let $V:S\to[0,\infty)$ be measurable and $\kappa(x)$-integrable for every $x$. Assume:
--
--   1. **Lyapunov (geometric drift) condition:** for some $\gamma\in[0,1)$ and $K>0$,
--   $$\int V\,d\kappa(x)\le\gamma V(x)+K\qquad(x\in S);$$
--   2. **Minorization on a sublevel set:** for some $\alpha\in(0,1)$, some $R>2K/(1-\gamma)$ and some probability measure $\nu$, every $x$ with $V(x)\le R$ satisfies $\kappa(x)\ge\alpha\,\nu$.
--
--   Then there exist $\beta>0$ and $\bar\alpha\in[0,1)$ such that the weighted seminorm
--   $$|||\varphi|||_\beta=\sup_{x\ne y}\frac{|\varphi(x)-\varphi(y)|}{2+\beta V(x)+\beta V(y)}$$
--   contracts under $\kappa$: every measurable $\varphi$ with $|||\varphi|||_\beta\le1$ satisfies
--   $$\Big|\int\varphi\,d\kappa(x)-\int\varphi\,d\kappa(y)\Big|\le\bar\alpha\,\big(2+\beta V(x)+\beta V(y)\big)\qquad(x,y\in S).$$
--
--   This is Harris' ergodic theorem in the form of Hairer–Mattingly. Iterated along the skeleton chain $P_T$ of the limiting diffusion, whose Lyapunov condition is Lemma A.1, it yields the $V$-weighted exponential ergodicity $\|P_t^*\nu-\mu\|_{\mathrm{TV},V}\le C(1+\nu(V))e^{-ct}$ of Lemma A.1 (ii). That ergodicity is what makes the Stein solution (3.2) well defined (Lemma 3.2) and gives the bound $|f(x)|\le C\|h\|_\infty(1+|x|^2)$ of Proposition 3.1.
-- source:
--   Hairer & Mattingly, Yet another look at Harris' ergodic theorem for Markov chains, Seminar on Stochastic Analysis, Random Fields and Applications VI, Progr. Probab. 63 (2011) 109-117, Assumptions 1-2, Lemma 2.1 and Theorem 3.1 (arXiv:0810.2777); used for Jin-Pang-Xu-Xu arXiv:2209.07361v1, Appendix A, Lemma A.1 (ii) (via Dieker-Gao, Theorem 3)

import Mathlib
open MeasureTheory
open scoped ENNReal

namespace GPhNGIDiffusion.OccupationCLT

theorem harris_contraction {S : Type*} [MeasurableSpace S] (κ : S → Measure S)
    [∀ x, IsProbabilityMeasure (κ x)] (V : S → ℝ) (hVm : Measurable V) (hV0 : ∀ x, 0 ≤ V x)
    (γ K : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hK : 0 < K)
    (hVint : ∀ x, Integrable V (κ x)) (hlyap : ∀ x, ∫ y, V y ∂κ x ≤ γ * V x + K)
    (α R : ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hR : 2 * K / (1 - γ) < R)
    (ν : Measure S) [IsProbabilityMeasure ν]
    (hmin : ∀ x, V x ≤ R → ENNReal.ofReal α • ν ≤ κ x) :
    ∃ ab β : ℝ, 0 < β ∧ 0 ≤ ab ∧ ab < 1 ∧ ∀ φ : S → ℝ, Measurable φ →
      (∀ x y, |φ x - φ y| ≤ 2 + β * V x + β * V y) →
      ∀ x y, |∫ z, φ z ∂κ x - ∫ z, φ z ∂κ y| ≤ ab * (2 + β * V x + β * V y) := by sorry

end GPhNGIDiffusion.OccupationCLT
