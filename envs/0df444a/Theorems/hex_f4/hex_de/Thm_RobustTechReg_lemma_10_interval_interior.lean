-- Prove2me | Theorems.hex_f4.hex_de.Thm_RobustTechReg_lemma_10_interval_interior
-- name    : RobustTechReg.lemma_10_interval_interior
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-19T13:36:56.324756+00:00
-- url     : https://prove2.me/theorems/f4de58b9-bbcb-5006-a5e1-dd6fbff607b7
-- title:
--   Lemma 10, interval $\mathcal L$, interior prior
-- statement:
--   This is Lemma 10 of the source for a continuous technology space and an interior prior.
--
--   Let $\mathcal L=[a,b]$ with $a\le b$, let $\mu_0\in(0,1)$, let $v$ be a principal payoff and $g$ a strictly increasing convex function. Write $U=g\circ v$ for the agent's payoff. Assume that the weak-optimism continuation path
--
--   $$
--   \gamma(l)=\begin{cases}\mu_0,& l<l^*_U(\mu_0),\\ \mu^*_U(l),& l\ge l^*_U(\mu_0)\end{cases}
--   $$
--
--   is nondecreasing and right-continuous on $\mathcal L$. Then Nature's problem
--
--   $$
--   \inf_{f}\int V(\mu,l)\,f(d\mu,dl)\quad\text{s.t. [Martingale], [OC-C], [OC-S]}
--   $$
--
--   has a solution $f$ in the set $E$ of direct and extremal distributions, i.e. $\operatorname{supp} f\subseteq(\{0,\mu^*_U(l)\}\times[0,L))\cup(\{0,1\}\times\{L\})$.
--
--   Together with the [boundary-prior case](p2m:theorem/44725354-907f-561e-9f29-466ed139907b), this gives the [interval case of Lemma 10](p2m:theorem/84752c9c-9f23-5de6-bdc2-25a32991a2e0).
--
--   **Formalization Note** $V$ is `v.ind`, $U$ is `(v.comp g).ind`, (N*) is `SolvesNStar`, $E$ is `IsDirectExtremal`, and $\gamma$ is `woPath`.
-- source:
--   Koh–Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Appendix B.1, p. 74, Lemma 10 (problem (N*) p. 73, set E p. 74)

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism
import Definitions.hex_38.hex_10.Def_RobustTechReg_SolvesNStar

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg
theorem lemma_10_interval_interior (L : TechSpace) (a b : ℝ) (hab : a ≤ b)
    (hL : L.carrier = Set.Icc a b) (μ₀ : ℝ) (hμ₀ : μ₀ ∈ Set.Ioo (0 : ℝ) 1) (v : StatePayoff)
    (hv : IsPrincipalPayoff v) (g : ℝ → ℝ) (hg : StrictMono g) (hgc : ConvexOn ℝ Set.univ g)
    (hmono : Monotone (woPath (v.comp g) L μ₀))
    (hrc : ∀ l, ContinuousWithinAt (woPath (v.comp g) L μ₀) (Set.Ici l) l) :
    ∃ f : Measure (ℝ × ℝ), IsDirectExtremal L (v.comp g) f ∧ SolvesNStar L μ₀ v (v.comp g) f := by sorry
end RobustTechReg
