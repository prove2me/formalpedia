-- Prove2me | Theorems.hex_fb.hex_b6.Thm_HitRunGaps_Spectral_KV_mollify_gradEqDiv
-- name    : HitRunGaps.Spectral.KV.mollify_gradEqDiv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:58:16.532391+00:00
-- url     : https://prove2.me/theorems/fbb6b0d6-c538-5be1-87ce-418ce7820b8e
-- title:
--   Mollification preserves $\nabla h=\operatorname{div}G$ at interior points
-- statement:
--   Let $K\subset\mathbb R^n$ be bounded and open, let $h\in L^2(K)$ and $G_{ij}\in L^2(K)$ satisfy $\nabla h=\operatorname{div}G$ in the sense of distributions on $K$, and let $\rho$ be a normalized smooth bump supported in $\bar B(0,\varepsilon)$. Extending $h,G$ by zero outside $K$, at every point $x$ with $\bar B(x,\varepsilon)\subseteq K$,
--   $$\partial_i(\rho*h)(x)=\sum_j\partial_j(\rho*G_{ij})(x)\qquad(i=1,\dots,n).$$
--
--   This is the regularization step behind Lemma B.5: mollified data satisfy the same equation classically away from the boundary.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), Lemma B.5 (p. 15): 'by a standard regularization argument'; Evans, PDE, §5.3.1.

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem mollify_gradEqDiv {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (h : L2 K) (G : Fin n → Fin n → L2 K)
    (heq : GradEqDiv h G) (ψ : ContDiffBump (0 : Space n)) {x : Space n}
    (hx : Metric.closedBall x ψ.rOut ⊆ K) (i : Fin n) :
    HunterPDE.Shared.partialDeriv
        (ψ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator (fun y => h y)) i x =
      ∑ j, HunterPDE.Shared.partialDeriv
        (ψ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          K.indicator (fun y => G i j y)) j x := by sorry

end HitRunGaps.Spectral.KV
