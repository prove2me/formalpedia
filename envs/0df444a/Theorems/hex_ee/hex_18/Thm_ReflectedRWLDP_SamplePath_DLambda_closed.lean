-- Prove2me | Theorems.hex_ee.hex_18.Thm_ReflectedRWLDP_SamplePath_DLambda_closed
-- name    : ReflectedRWLDP.SamplePath.DLambda_closed
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T08:45:27.264061+00:00
-- url     : https://prove2.me/theorems/ee18cee4-319b-5458-9cf2-84c412c064fc
-- title:
--   Sublevel sets of $\sum(\text{jumps})^\alpha$ in $\mathbb D^{(\lambda)}$ are $M_1'$-closed
-- statement:
--   Let $\lambda\ge0$ and $0<\alpha<1$. Write $\mathbb D^{(\lambda)}[0,1]$ for the paths $\xi(t)=\lambda t+\zeta(t)$ with $\zeta$ a nondecreasing pure-jump path, $\zeta(0)\ge0$ (p. 6). For $\xi\in\mathbb D[0,1]$ put
--   $$J_\alpha(\xi)=\sum_{t\in[0,1]:\ \xi(t)\ne\xi(t-)}\big(\xi(t)-\xi(t-)\big)^{\alpha}\in[0,\infty],\qquad \xi(0-)=0 .$$
--   Let $C<\infty$ and let $\xi_n\in\mathbb D^{(\lambda)}[0,1]$ satisfy $J_\alpha(\xi_n)\le C$ for all $n$ and $d_{M_1'}(\xi_n,\xi)\to0$ for some $\xi\in\mathbb D[0,1]$. Then
--   $$\xi\in\mathbb D^{(\lambda)}[0,1]\qquad\text{and}\qquad J_\alpha(\xi)\le C .$$
--
--   This is the lower semicontinuity of the rate function $I_Z(\xi)=B^*_0\,J_\alpha(\xi)$ on $\mathbb D^{(\lambda)}[0,1]$ (and $+\infty$ elsewhere) with respect to the $M_1'$ topology, which together with relative compactness gives the goodness of $I_Z$ asserted in Lemma 3.7. It is the $M_1'$ counterpart of Lemma 3.5 (the supremum of the finite-dimensional rates $\tilde I_{\mathbf t}$ equals $I_Z$). The restriction $\alpha<1$ is essential: for $\alpha=1$ step functions approximate the Cantor function, which is not pure jump.
--
--   **Formalization Note** $J_\alpha$ is `jumpPowSum ξ α`, valued in $[0,\infty]$.
-- source:
--   Bazhba, Blanchet, Rhee, Zwart, Sample-Path Large Deviations for Unbounded Additive Functionals of the Reflected Random Walk, arXiv:2003.14381v3, p. 14-15, rate function I_Z of (3.13), Lemma 3.5 and the goodness claim of Lemma 3.7

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-- **Closedness of the sublevel sets of `∑ (jumps)^α` in `𝔻^{(λ)}[0,1]`** (the lower semicontinuity
behind the goodness of `I_Z` in Lemma 3.7, p. 15, cf. Lemma 3.5): for `λ ≥ 0` and `0 < α < 1`, if
`ξₙ ∈ 𝔻^{(λ)}[0,1]`, `∑_t (ξₙ(t) − ξₙ(t−))^α ≤ C < ∞` for all `n`, and `ξₙ → ξ` in `d_{M₁′}`, then
`ξ ∈ 𝔻^{(λ)}[0,1]` and `∑_t (ξ(t) − ξ(t−))^α ≤ C`. -/
theorem DLambda_closed (lam α : ℝ) (hlam : 0 ≤ lam) (hα0 : 0 < α) (hα1 : α < 1)
    (C : ℝ≥0∞) (hC : C ≠ ⊤) (u : ℕ → DPath 1) (ξ : DPath 1) (hu : ∀ n, u n ∈ DLambda 1 lam)
    (huC : ∀ n, jumpPowSum (u n) α ≤ C) (hconv : Tendsto (fun n => dM1 (u n) ξ) atTop (𝓝 0)) :
    ξ ∈ DLambda 1 lam ∧ jumpPowSum ξ α ≤ C := by
  sorry

end ReflectedRWLDP.SamplePath
