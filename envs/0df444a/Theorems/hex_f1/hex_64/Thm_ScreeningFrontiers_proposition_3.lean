-- Prove2me | Theorems.hex_f1.hex_64.Thm_ScreeningFrontiers_proposition_3
-- name    : ScreeningFrontiers.proposition_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:55.863346+00:00
-- url     : https://prove2.me/theorems/f1643333-4aba-5742-a310-cb7208727b83
-- title:
--   Proposition 3 — threshold contracts are optimal under log-modular kernels
-- statement:
--   In the contract setting ($v(x,t)=\int x(s)u(s,t)dG(s)$ on bounded measurable $x:[0,1]\to[0,1]$, $G$ absolutely continuous with full support, $u>0$ bounded, $C^1$ in $t$ with bounded $u_t$) with $u$ strictly increasing in $t$: if $u$ is log-supermodular then $\{1_{[0,k]}\}_{k\in[0,1]}$ is an optimal menu, and if $u$ is log-submodular then $\{1_{[k,1]}\}_{k\in[0,1]}$ is an optimal menu, for every admissible type distribution and redistributive welfare weight.
--
--   Differences from the source:
--   - reading: "optimal menu" (robust optimality, p. 13) → the conclusion for every admissible type distribution and every redistributive welfare weight; reason: the paper's results are stated for all F and λ (p. 13)
--   - encoding: mechanisms are measurable maps → measurable maps whose value and payment are integrable under the type distribution; reason: automatic for IC/IR mechanisms: the indirect utility is monotone and bounded, so payments are bounded
--   - encoding: F continuously differentiable with a positive density f on [t̲,t̄] → a density f continuous and positive on [t̲,t̄] with ∫ f = 1, t̲ < t̄; reason: same distributions
--   - encoding: bounded measurable functions with the L¹ norm → L¹(G) classes with values in [0,1] G-a.e., Borel σ-algebra of the L¹(G) norm; reason: G-a.e. equal functions have the same value for every type
--   - encoding: u log-super/submodular → multiplicative forms for s < s', t < t'; reason: equivalent for positive u
--   - encoding: ∅ in every menu → the zero contract (k = 0, resp. k = 1) has value 0 and plays the role of ∅; reason: same objects
--   - encoding: G absolutely continuous with full support → in addition a probability measure on [0,1]; reason: v(x,t) must be finite, so G is a finite measure; scaling G by c > 0 and u by 1/c changes no value, so every finite G is covered by a probability measure G/c with kernel c·u, which keeps all hypotheses on u
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Proposition 3, p. 20

import Mathlib
import Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
import Definitions.hex_64.hex_ba.Def_ScreeningFrontiers_Contracts

open MeasureTheory Set

namespace ScreeningFrontiers

/-- **Proposition 3** (arXiv:2602.20087v2, Proposition 3, p. 20). Suppose `u(s,t)` is strictly
increasing in `t`. If `u` is log-supermodular, then `{1_{[0,k]}}_k` is an optimal menu. If `u` is
log-submodular, then `{1_{[k,1]}}_k` is an optimal menu.

Setting (p. 20): allocations are bounded measurable `x : [0,1] → [0,1]` with the `L¹` norm,
`v(x,t) = ∫ x(s) u(s,t) dG(s)`, with `u` positive, bounded, measurable, `C¹` in `t` with uniformly
bounded `u_t`, and `G` absolutely continuous with full support on `[0,1]`. The allocation space is
not compact. Log-modularity (of the positive `u`) is stated multiplicatively. "Optimal" is for every
admissible type distribution and redistributive welfare weight. -/
theorem proposition_3 (tl th : ℝ) (G : Measure ℝ) (u : ℝ → ℝ → ℝ)
    (hset : IsContractSetting tl th G u)
    (hinc : ∀ s ∈ Icc (0 : ℝ) 1, StrictMonoOn (u s) (Icc tl th)) :
    ((∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s < s' → ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' →
        u s t * u s' t' ≥ u s' t * u s t') →
      ∀ f : ℝ → ℝ, IsAdmissibleDensity tl th f → ∀ lam : ℝ → ℝ,
        IsRedistributive (Icc tl th) (densityMeasure tl th f) lam →
          OptimalMenu (contractValue G u) (Icc tl th) (contractAllocations G)
            (densityMeasure tl th f) lam (lowerIndicatorMenu G)) ∧
    ((∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, s < s' → ∀ t ∈ Icc tl th, ∀ t' ∈ Icc tl th, t < t' →
        u s t * u s' t' ≤ u s' t * u s t') →
      ∀ f : ℝ → ℝ, IsAdmissibleDensity tl th f → ∀ lam : ℝ → ℝ,
        IsRedistributive (Icc tl th) (densityMeasure tl th f) lam →
          OptimalMenu (contractValue G u) (Icc tl th) (contractAllocations G)
            (densityMeasure tl th f) lam (upperIndicatorMenu G)) := by sorry

end ScreeningFrontiers
