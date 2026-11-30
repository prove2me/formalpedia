-- Prove2me | Theorems.hex_ef.hex_c8.Thm_SubdetDiameter_Gauss_stdGaussian_density
-- name    : SubdetDiameter.Gauss.stdGaussian_density
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:55.863642+00:00
-- url     : https://prove2.me/theorems/efc85ef7-55af-5dd6-af65-435fa4bd0e9d
-- title:
--   Density of the standard Gaussian measure on $\mathbb R^n$
-- statement:
--   The standard Gaussian measure $\gamma_n$ on $\mathbb R^n$ (Mathlib's `stdGaussian` on `EuclideanSpace ℝ (Fin n)`) has density
--
--   $$\frac{d\gamma_n}{dx}=(2\pi)^{-n/2}e^{-\|x\|^2/2}$$
--
--   with respect to Lebesgue measure.
--
--   This identifies the abstract definition of the standard Gaussian with the usual density, which is needed for change-of-variables computations with Gaussian measures of cones.
-- source:
--   Standard fact; specialization of the multivariate Gaussian density (platform theorem BosonicResources.multivariateGaussian_density) to mean 0 and covariance I

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem stdGaussian_density (n : ℕ) :
    stdGaussian (EuclideanSpace ℝ (Fin n)) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).withDensity (fun x =>
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ n * Real.exp (-‖x‖ ^ 2 / 2))) := by sorry

end SubdetDiameter.Gauss
