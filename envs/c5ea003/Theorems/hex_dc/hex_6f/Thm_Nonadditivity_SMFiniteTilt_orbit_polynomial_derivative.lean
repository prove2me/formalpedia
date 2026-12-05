-- Prove2me | Theorems.hex_dc.hex_6f.Thm_Nonadditivity_SMFiniteTilt_orbit_polynomial_derivative
-- name    : Nonadditivity.SMFiniteTilt.orbit_polynomial_derivative
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:25:11.343205+00:00
-- url     : https://prove2.me/theorems/dc6f8138-9106-5953-b8bd-7d9aff9398ce
-- title:
--   The logarithmic derivative is the orbit mean of log w plus the reference entropy term
-- statement:
--   The logarithmic derivative is the orbit mean of log w plus the reference entropy term.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltPolynomial.lean#L68-L98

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

theorem Nonadditivity.SMFiniteTilt.orbit_polynomial_derivative (X : Mat) (R : Y → Mat) (q : ℝ) (b : d → ℝ)
    (hb : ∀ i, 0 ≤ b i) (w : Y → ℝ)
    (avg : ∀ i j, (q:ℂ) * ∑ y, R y i j = diagonal (fun i => (b i : ℂ)) i j)
    (geom : ∀ f : ℝ → ℝ, (∑ i, X i i * (f (b i) : ℂ)) = ∑ i, (b i : ℂ) * (f (b i) : ℂ)) :
    let Z := diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ))
    (∑ a, orbitCoeff X R q b a * (orbitExponent w b a : ℂ)).re =
      (∑ y, (q*(X*Z*R y*Z).trace.re)*Real.log (w y)) + ∑ i, b i*Real.log (b i) := by sorry
