-- Prove2me | Theorems.hex_fd.hex_53.Thm_AgnGaussTomo_robust_gaussian_parameter_estimation
-- name    : AgnGaussTomo.robust_gaussian_parameter_estimation
-- status  : Proved
-- author  : @Senrui Chen
-- created : 2026-12-08T21:05:39.21749+00:00
-- url     : https://prove2.me/theorems/fd531c97-1ecc-54a0-b577-f390a9c03e47
-- title:
--   Robust Gaussian estimation from samples under total variation contamination
-- statement:
--   Fix $d\ge1$, $0<\delta<1$, and $0<o\le1$. There exist measurable estimates $\hat\mu$ and $\hat\Sigma$, with $\hat\Sigma$ positive definite for every transcript, using at most
--   $$32768\,\frac{d^2}{o^2}\log(e+d+1/\delta+1/o)$$
--   independent observations. For every probability law $P$ on $\mathbb R^d$, with probability at least $1-\delta$ over those observations, simultaneously for all nondegenerate Gaussian laws $Q$ within total variation distance $o$ of $P$, the estimated Gaussian satisfies $d_{\rm TV}(\mathcal N(\hat\mu,\hat\Sigma), Q)\le 7o$.
--
--   This supplies the statistical sample guarantee used by Theorem 3.2 of *Finding Gaussian Structure in Bosonic States*. It asserts existence of a measurable estimator. The proof uses countable minimum-distance selection, uniform convergence on quadratic likelihood-ratio tests, and separability in total variation. The statement does not assert a computational runtime.
-- source:
--   Arulandu, Chen, Chen, Li and Ma, Finding Gaussian Structure in Bosonic States, arXiv:2610.06810, §2.3 and Theorem 3.2. The proof uses the information-theoretic Scheffé/VC argument and the StatLean VC uniform-deviation proof (revision b972a0814e305fc132179660e3b2f9f1bfaf5b92).

import Mathlib
import Definitions.hex_c7.hex_8c.Def_TotalVariationDist

open MeasureTheory ProbabilityTheory MarkovChainCLT
open scoped ENNReal

theorem AgnGaussTomo.robust_gaussian_parameter_estimation (d : ℕ) (hd : 1 ≤ d) (δ o : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) (ho : 0 < o) (ho1 : o ≤ 1) :
    ∃ (N : ℕ)
      (meanEst : (Fin N → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
      (covEst : (Fin N → EuclideanSpace ℝ (Fin d)) → Matrix (Fin d) (Fin d) ℝ),
      (N : ℝ) ≤ 32768 * (d : ℝ)^2 * Real.log (Real.exp 1 + d + 1/δ + 1/o) / o^2 ∧
      Measurable meanEst ∧ (∀ i j, Measurable (fun x => covEst x i j)) ∧
      (∀ x, (covEst x).PosDef) ∧
      ∀ P : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
        ∃ G : Set (Fin N → EuclideanSpace ℝ (Fin d)), MeasurableSet G ∧
          ENNReal.ofReal (1 - δ) ≤ (Measure.pi fun _ : Fin N => (P : Measure _)) G ∧
          ∀ x ∈ G, ∀ (μ : EuclideanSpace ℝ (Fin d)) (S : Matrix (Fin d) (Fin d) ℝ),
            S.PosDef → tvDist (P : Measure _) (multivariateGaussian μ S) ≤ o →
            tvDist (multivariateGaussian (meanEst x) (covEst x)) (multivariateGaussian μ S) ≤ 7*o := by sorry
