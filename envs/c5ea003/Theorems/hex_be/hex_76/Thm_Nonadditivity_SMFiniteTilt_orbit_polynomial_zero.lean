-- Prove2me | Theorems.hex_be.hex_76.Thm_Nonadditivity_SMFiniteTilt_orbit_polynomial_zero
-- name    : Nonadditivity.SMFiniteTilt.orbit_polynomial_zero
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:25:41.875634+00:00
-- url     : https://prove2.me/theorems/be76d991-c226-525e-a8c4-3c920eb00e84
-- title:
--   Under the trace and spectral identities for the orbit, its polynomial coefficients sum to one
-- statement:
--   Under the trace and spectral identities for the orbit, its polynomial coefficients sum to one.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteTiltPolynomial.lean#L51-L66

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

theorem Nonadditivity.SMFiniteTilt.orbit_polynomial_zero (X : Mat) (R : Y → Mat) (q : ℝ) (b : d → ℝ)
    (hb : ∀ i, 0 ≤ b i) (mass : ∑ i, b i = 1)
    (avg : ∀ i j, (q:ℂ) * ∑ y, R y i j = diagonal (fun i => (b i : ℂ)) i j)
    (geom : ∀ f : ℝ → ℝ, (∑ i, X i i * (f (b i) : ℂ)) = ∑ i, (b i : ℂ) * (f (b i) : ℂ)) :
    ∑ a, orbitCoeff X R q b a = 1 := by sorry
