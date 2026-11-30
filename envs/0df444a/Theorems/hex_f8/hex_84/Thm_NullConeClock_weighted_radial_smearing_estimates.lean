-- Prove2me | Theorems.hex_f8.hex_84.Thm_NullConeClock_weighted_radial_smearing_estimates
-- name    : NullConeClock.weighted_radial_smearing_estimates
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T02:33:09.922415+00:00
-- url     : https://prove2.me/theorems/f8849a76-049e-4184-9e1e-af4d23d746c8
-- title:
--   Uniform weighted bracket and Gram estimates for Baraiya’s radial cells
-- statement:
--   Use the two trigonometric profiles of the null-clock calculation on a radial cell with midpoint m and width l. After factoring out the dimensional scales, the relative errors in the bracket and the square root of the Gram determinant are bounded by C times |l/m|, with a common positive C and a common neighborhood of zero. The leading constants are π/4 and √10/32. The Gram matrix is positive definite throughout that neighborhood.
-- source:
--   Vishal Singh Baraiya, zero-point focusing, Lemma 1 steps 2–3. The substitution t=m+l(x−1/2) gives the normalized bracket K and the Gram moments with weight (1+(l/m)(x−1/2))³. This proves the relative estimates from the published unit-cell integrals. https://doi.org/10.5281/zenodo.24577549

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Real Filter intervalIntegral
open scoped Topology

theorem NullConeClock.weighted_radial_smearing_estimates :
    let u := fun x : ℝ => Real.sin (Real.pi*x)^2 * Real.sin (2*Real.pi*x)
    let v := fun x : ℝ => Real.sin (Real.pi*x)^2 * (Real.cos (2*Real.pi*x)+1/2)
    let M := fun (n : ℕ) (f : ℝ → ℝ) (r : ℝ) => ∫ x in (0:ℝ)..1, (1+r*(x-1/2))^n * f x
    let a := M 3 (fun x => u x^2)
    let b := M 3 (fun x => u x * v x)
    let d := M 3 (fun x => v x^2)
    let D := fun r => a r * d r - (b r)^2
    let K := fun r => M 2 (fun x => deriv u x * v x) r + r*M 1 (fun x => u x*v x) r +
      r^2*M 0 (fun x => u x * ∫ y in (0:ℝ)..x, v y) r
    ∃ C > 0, ∃ δ > 0, ∀ r : ℝ, |r| < δ →
      0 < a r ∧ 0 < D r ∧ |K r / (Real.pi/4)-1| ≤ C*|r| ∧
      |Real.sqrt (D r) / (Real.sqrt 10/32)-1| ≤ C*|r| := by sorry
