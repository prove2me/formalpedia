-- Prove2me | Theorems.hex_e4.hex_0a.Thm_UnknownLoads_Coxian_relCompactLipLimits_of_asymp_lipschitz
-- name    : UnknownLoads.Coxian.relCompactLipLimits_of_asymp_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:46:34.821371+00:00
-- url     : https://prove2.me/theorems/e40affee-ef49-5dd0-8bc3-f98c4072aac6
-- title:
--   Arzelà–Ascoli for asymptotically Lipschitz paths: bounded + eventually $(L,\varepsilon)$-Lipschitz $\Rightarrow$ relatively compact with Lipschitz limits
-- statement:
--   **Relative compactness of asymptotically Lipschitz paths (Arzelà–Ascoli type).**
--
--   Let $X$ be a countable set, $T\in\mathbb R$, and let $F_n:[0,T]\to\mathbb R^{X}$, $n\in\mathbb N$, be a sequence of (not necessarily continuous) paths. Assume that for every coordinate $x\in X$:
--
--   1. the coordinate is uniformly bounded: there is $M_x$ with $|F_n(t,x)|\le M_x$ for all $n$ and $t\in[0,T]$;
--   2. the coordinate is asymptotically Lipschitz: there is $L_x\ge0$ such that for every $\varepsilon>0$ and all sufficiently large $n$,
--   $$|F_n(t,x)-F_n(t',x)|\le L_x|t-t'|+\varepsilon\qquad\text{for all }t,t'\in[0,T].$$
--
--   Then $\{F_n\}$ is relatively compact with respect to $\varrho$ (coordinatewise uniform convergence on $[0,T]$): every subsequence has a further subsequence along which every coordinate converges uniformly on $[0,T]$; moreover, the limit of every such convergent subsequence has Lipschitz coordinates (with constant $L_x$).
--
--   This is the compactness principle behind Proposition 14 of Goldsztajn, Borst and van Leeuwaarden (and Proposition 4 there, following Bramson, *State space collapse*, 1998): the coordinate processes $\mathcal A_n(\nu)$, $\mathcal P_n(\nu,m)$, $\mathcal D_n(\nu,m)$ and $s_n(\nu)$ are càdlàg jump processes, bounded and asymptotically Lipschitz by the functional strong law for the driving Poisson processes.
--
--   **Formalization Note** Relative compactness and Lipschitz limits are encoded by the platform predicate `RelCompactLipLimits` of the definition file `UnknownLoads_Coxian_NicePaths`.
-- source:
--   Goldsztajn, Borst, van Leeuwaarden, Learning and balancing unknown loads in large-scale systems, arXiv:2012.10142v3, https://arxiv.org/abs/2012.10142v3, p. 40, Proposition 14 (proof analogous to Proposition 4 and Appendix A, after Bramson 1998, https://doi.org/10.1023/A:1019108120366)

import Mathlib
import Definitions.hex_bf.hex_6e.Def_UnknownLoads_Coxian_NicePaths
open MeasureTheory Filter Topology

theorem UnknownLoads.Coxian.relCompactLipLimits_of_asymp_lipschitz {X : Type*} [Countable X]
    (F : ℕ → ℝ → X → ℝ) (T : ℝ) (hbdd : ∀ x, ∃ M : ℝ, ∀ n, ∀ t ∈ Set.Icc 0 T, |F n t x| ≤ M)
    (hlip : ∀ x, ∃ L : ℝ, 0 ≤ L ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Set.Icc 0 T,
      ∀ t' ∈ Set.Icc 0 T, |F n t x - F n t' x| ≤ L * |t - t'| + ε) :
    UnknownLoads.Coxian.RelCompactLipLimits F T := by sorry
