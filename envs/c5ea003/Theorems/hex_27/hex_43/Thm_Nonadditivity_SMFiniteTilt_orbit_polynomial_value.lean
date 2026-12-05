-- Prove2me | Theorems.hex_27.hex_43.Thm_Nonadditivity_SMFiniteTilt_orbit_polynomial_value
-- name    : Nonadditivity.SMFiniteTilt.orbit_polynomial_value
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:25:41.707183+00:00
-- url     : https://prove2.me/theorems/27436066-8eb9-5250-9983-34c70271e223
-- title:
--   Writing the exponential polynomial as a displaced-state trace at every point of the strip
-- statement:
--   Writing the exponential polynomial as a displaced-state trace at every point of the strip.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltPolynomial.lean#L100-L119

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_1b.hex_07.Def_CapacityGap_SMFiniteTiltPolynomial
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The value and derivative of the finite displacement polynomial at zero. -/


open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Finset Matrix Complex
open scoped Matrix ComplexOrder
variable {d Y : Type*} [Fintype d] [DecidableEq d] [Fintype Y]
local notation "Mat" => Matrix d d ℂ

theorem Nonadditivity.SMFiniteTilt.orbit_polynomial_value (X : Mat) (R : Y → Mat) (q : ℝ) (b : d → ℝ)
    (w : Y → ℝ) (z : ℂ) :
    let D := diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ) *
      Complex.exp (z * ((Real.log (b i)/2 : ℝ) : ℂ)))
    (∑ a, orbitCoeff X R q b a * Complex.exp (z*(orbitExponent w b a:ℂ))) =
      ∑ y, (q:ℂ)*Complex.exp (z*(Real.log (w y):ℂ))*(X*D*R y*D).trace := by sorry
