-- Prove2me | Theorems.hex_e8.hex_8f.Thm_Kyprianou_Ch01_stableAlphaOneTripletToTwoSidedKernelNonnegative
-- name    : Kyprianou.Ch01.stableAlphaOneTripletToTwoSidedKernelNonnegative
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-19T15:55:24.688514+00:00
-- url     : https://prove2.me/theorems/e88f3cd3-93c2-4af8-9f1d-35a537dd7b05
-- title:
--   Exact alpha-one two-sided Lévy triplet kernel conversion under nonnegative intensities
-- statement:
--   For the exact original index-one two-sided Lévy power-law measure and zero Gaussian variance, the signed Lévy–Khintchine exponent equals negative drift plus the positive and reflected-negative compensated oscillatory kernels with their original cpos,cneg multipliers. Includes the precise truncation 1_{r<1}, measure reflection and pointwise 1/r² identity. The nonnegative intensity assumptions are essential: ENNReal.ofReal clips negative real densities to zero.
-- source:
--   Kyprianou (2006) Chapter 1 Exercise 1.4, alpha one: original two-sided Levy jump integral reduction.

import Mathlib
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
open MeasureTheory ProbabilityTheory Kyprianou.Ch01 Set Complex
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch01.stableAlphaOneTripletToTwoSidedKernelNonnegative
    (T : ProbabilityTheory.LevyKhintchineTriple)
    (cpos cneg : ℝ) (hcpos : 0 ≤ cpos) (hcneg : 0 ≤ cneg) :
    let alpha : ℝ := 1
    let Pi : Measure ℝ :=
      (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
        (fun x : ℝ => ENNReal.ofReal (cpos * x ^ (-alpha - 1))) +
      (volume.restrict (Set.Iio (0 : ℝ))).withDensity
        (fun x : ℝ => ENNReal.ofReal (cneg * |x| ^ (-alpha - 1)))
    let F : ℝ → ℂ := fun xi =>
      ∫ r in Set.Ioi (0 : ℝ),
        ((1 : ℂ) - Complex.exp (Complex.I * (((xi * r : ℝ) : ℂ))) +
            Complex.I * (((xi * r : ℝ) : ℂ)) *
              (if r < 1 then (1 : ℂ) else 0)) /
          ((((r : ℝ) ^ (2 : ℕ)) : ℝ) : ℂ) ∂volume
    T.gaussianVariance = 0 →
    T.levyMeasure = Pi →
    ∀ xi : ℝ,
      -Kyprianou.Ch01.levyTripleExponent T xi =
      -(Complex.I * (((T.drift * xi : ℝ) : ℂ))) +
        (cpos : ℂ) * F xi + (cneg : ℂ) * F (-xi) := by sorry
