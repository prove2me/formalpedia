-- Prove2me | Theorems.hex_e5.hex_c4.Thm_IdentityTesting39_ExactRadius_head_closeness
-- name    : IdentityTesting39.ExactRadius.head_closeness
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:51:53.458735+00:00
-- url     : https://prove2.me/theorems/e5c4c45a-2d02-5b23-91d6-c317488bbcbf
-- title:
--   §6.3: product Poisson-mixture closeness from coordinatewise χ² and total-variation bounds
-- statement:
--   There is an absolute constant $C>0$ with the following property. Let $\iota$ be a finite label set with head label $i_0$, let $n>0$, and let $U_i\sim\mathrm{TP}(\ell_i,u_i,p_i)$, $i\ne i_0$, be nonnegative two-point laws with means $m_i$ and variances $v_i$. Let $A$ be a set of tail labels on which $m_i>0$ and the centered support is bounded by $n\max\{(u_i-m_i)^2,(\ell_i-m_i)^2\}\le m_i$. Put $\beta=\sum_{i\ne i_0}m_i$ and $r_{i_0}=1-\beta$, $r_i=m_i$ otherwise. Then the product of the scalar Poisson mixtures $\mathbb E\,\mathrm{Poi}(nU_i)$, together with $\mathrm{Poi}(n(1-\beta)^+)$ at the head, satisfies
--
--   $$\operatorname{TV}\Bigl(\bigotimes_i\mathbb E\,\mathrm{Poi}(nU_i),\ \mathrm{Poi}(nr)\Bigr)\le\sqrt{\exp\Bigl(C\,n^2\sum_{i\in A}\frac{v_i^2}{m_i^2}\Bigr)-1}\;+\;n^2\sum_{i\notin A\cup\{i_0\}}v_i .$$
--
--   This combines the χ² bound (10) on the local coordinates, which multiplies over independent coordinates, with the total-variation bound (9) on the remaining coordinates, as in §6.3.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §6.3 (printed p.9: 'For product laws, one plus the χ-square divergence equals the product ...' and '(9) sums to O_L(j)'), §5 displays (9),(10) (printed pp.6–7)

import Definitions.hex_fc.hex_0f.Def_IdentityTesting39_ExactRadius_HeadLaws

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius

/-- §6.3, printed p.9: χ² for local coordinates via (10), total variation for the rest via (9). -/
theorem head_closeness :
    ∃ C : ℝ, 0 < C ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℝ) (i₀ : ι) (lo hi p : ι → ℝ) (A : Finset ι),
      0 < n → A ⊆ Finset.univ.erase i₀ →
      (∀ i, i ≠ i₀ → 0 ≤ lo i ∧ lo i ≤ hi i ∧ 0 ≤ p i ∧ p i ≤ 1) →
      (∀ i ∈ A, 0 < tpMean (lo i) (hi i) (p i) ∧
        n * max ((hi i - tpMean (lo i) (hi i) (p i))^2) ((lo i - tpMean (lo i) (hi i) (p i))^2) ≤
          tpMean (lo i) (hi i) (p i)) →
      let β := ∑ i ∈ Finset.univ.erase i₀, tpMean (lo i) (hi i) (p i)
      let r : ι → ℝ := fun i => if i = i₀ then 1 - β else tpMean (lo i) (hi i) (p i)
      MarkovChainCLT.tvDist
        (Measure.pi (fun i => if i = i₀ then poissonMeasure (Real.toNNReal (n*(1-β)))
          else scalarPoissonMixture n (twoPointLaw (lo i) (hi i) (p i))))
        (poissonExperiment n r) ≤
      Real.sqrt (Real.exp (C * (n^2 * ∑ i ∈ A,
          (tpVar (lo i) (hi i) (p i))^2 / (tpMean (lo i) (hi i) (p i))^2)) - 1) +
        n^2 * ∑ i ∈ (Finset.univ.erase i₀) \ A, tpVar (lo i) (hi i) (p i) := by sorry

end IdentityTesting39.ExactRadius
