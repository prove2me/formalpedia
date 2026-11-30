-- Prove2me | Theorems.hex_e2.hex_bf.Thm_NullConeJT_ads_tip_affine_parameter
-- name    : NullConeJT.ads_tip_affine_parameter
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-30T05:16:27.49282+00:00
-- url     : https://prove2.me/theorems/e2bf991c-8ab6-503b-9294-65c42768487d
-- title:
--   JT gravity §2.1 — Normalized affine parameter on the AdS₂ null ray
-- statement:
--   On the right incoming ray of the explicit AdS$_2$ strip, $u=L	ansigma$ is invertible with $sigma(u)=arctan(u/L)$. The ray expressed as $(sigma(u)-sigma_S,sigma(u))$ satisfies the affine geodesic equation. The proper distance and affine parameter obey $u=Lsinh(lambda/L)$ and $mathrm dlambda/mathrm du=1/cosh(lambda/L)$. The affine coordinate vanishes at the tip, and the distance derivative there equals one.
-- source:
--   Chandrasekaran, arXiv:2611.34924v1, §2.1, Eq. (2.4b). https://arxiv.org/html/2611.34924v1#S2.E4.2

import Definitions.hex_4a.hex_f2.Def_NullConeJTClockGeometry
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.Deriv.Prod

open NullConeJT

theorem NullConeJT.ads_tip_affine_parameter (L σS : ℝ) (radius : 0 < L) (cornerPos : 0 < σS)
    (cornerDomain : σS < Real.pi / 2) :
    (∀ τ σ, |σ| < Real.pi / 2 →
      sigmaOfAffine L (tipAffine L σ) = σ ∧
      tipAffine L σ = L * Real.sinh (properDistance L τ σ / L)) ∧
    (∀ τ u, |sigmaOfAffine L u| < Real.pi / 2 ∧ tipAffine L (sigmaOfAffine L u) = u ∧
      distanceInAffine L τ u = L * Real.arsinh (u / L) ∧
      HasDerivAt (distanceInAffine L τ) (Real.cosh (distanceInAffine L τ u / L))⁻¹ u) ∧
    (tipAffine L 0 = 0 ∧ ∀ τ, HasDerivAt (distanceInAffine L τ) 1 0) ∧
    (∀ u,
      let ray := fun t => (sigmaOfAffine L t - σS, sigmaOfAffine L t)
      let speed := fun t => L / (L ^ 2 + t ^ 2)
      let velocity := fun t => (speed t, speed t)
      let a := -(2 * L * u) / (L ^ 2 + u ^ 2) ^ 2
      HasDerivAt ray (velocity u) u ∧ HasDerivAt velocity (a, a) u ∧
        (a, a) + adsClockConnectionAcceleration L (sigmaOfAffine L u) (velocity u) = (0, 0)) := by sorry
