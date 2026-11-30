-- Prove2me | Theorems.hex_e5.hex_54.Thm_HitRunGaps_Spectral_KV_mollify_weakDeriv
-- name    : HitRunGaps.Spectral.KV.mollify_weakDeriv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:58:16.427315+00:00
-- url     : https://prove2.me/theorems/e554584e-65ce-5b91-bb56-0007878fddc6
-- title:
--   Mollification commutes with weak derivatives at interior points
-- statement:
--   Let $K\subset\mathbb R^n$ be bounded and open, let $f\in H^1(K)$ with weak derivatives $\partial_if\in L^2(K)$, and let $\rho$ be a normalized smooth bump supported in $\bar B(0,\varepsilon)$. Extending $f$ and $\partial_if$ by zero outside $K$, at every point $x$ with $\bar B(x,\varepsilon)\subseteq K$,
--   $$\partial_i(\rho*f)(x)=(\rho*\partial_if)(x).$$
--
--   This is the standard interior regularization of Sobolev functions.
--
--   **Formalization Note** Throughout, $K\subset\mathbb R^n$ is the platform carrier `Space n` $=\mathbb R^n$ with Lebesgue measure; $L^2(K)$ means `Lp ℝ 2 (volume.restrict K)`, `poincare K` is the platform's least Poincaré constant over the domain Sobolev class $H^1(K)$, `covarianceNorm K` is $\|\mathrm{Cov}(\pi_K)\|_{op}$ for the uniform law $\pi_K$, and `CertBound`, `TestGradLimit`, `frob`, `tr`, `skew`, `gaugeAt` are from the definition file `HitRunGaps_Spectral_KV_Cert`.
-- source:
--   Evans, Partial Differential Equations, 2nd ed., §5.3.1, Theorem 1; used in Kook–Vempala, Spectral Gaps of Hit-and-Run and Coordinate Hit-and-Run, STOC 2027 submission #207 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/207.pdf), Corollary 3.2 (p. 9).

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert

open MeasureTheory
open scoped Convolution
noncomputable section

namespace HitRunGaps.Spectral.KV

theorem mollify_weakDeriv {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (f : H1 K) (ψ : ContDiffBump (0 : Space n)) {x : Space n}
    (hx : Metric.closedBall x ψ.rOut ⊆ K) (i : Fin n) :
    HunterPDE.Shared.partialDeriv
        (ψ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] K.indicator (fun y => f.val y)) i x =
      (ψ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          K.indicator (fun y => f.grad i y)) x := by sorry

end HitRunGaps.Spectral.KV
