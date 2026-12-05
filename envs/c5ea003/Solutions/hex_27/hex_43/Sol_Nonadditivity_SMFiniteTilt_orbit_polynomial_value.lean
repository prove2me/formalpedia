-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.orbit_polynomial_value
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:47.828854+00:00
-- url     : https://prove2.me/submissions/6297e6ae-8b36-4ece-8346-34fa4a2853cd

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_1b.hex_07.Def_CapacityGap_SMFiniteTiltPolynomial
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Hilbert--Schmidt estimates used to interpolate displaced output states. -/

noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Finset Matrix WithLp
open scoped Matrix MatrixOrder ComplexOrder InnerProductSpace

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "Mat" => Matrix d d ℂ









/-- Expansion of a diagonally filtered trace in the reference eigenbasis. -/
theorem trace_diagonal_pair (X R : Mat) (u v : d → ℂ) :
    (X * Matrix.diagonal u * R * Matrix.diagonal v).trace =
      ∑ i, ∑ j, X i j * R j i * u j * v i := by
  change (∑ i, ((X * Matrix.diagonal u * R) * Matrix.diagonal v) i i) = _
  simp only [Matrix.mul_diagonal]
  simp only [Matrix.mul_apply (M := X * Matrix.diagonal u) (N := R),Matrix.mul_diagonal,Finset.sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Nonadditivity.SMFiniteTilt

end

/-! The value and derivative of the finite displacement polynomial at zero. -/


open Nonadditivity
open Nonadditivity.SMFiniteTilt
open Finset Matrix Complex
open scoped Matrix ComplexOrder
variable {d Y : Type*} [Fintype d] [DecidableEq d] [Fintype Y]
local notation "Mat" => Matrix d d ℂ

theorem solution (X : Mat) (R : Y → Mat) (q : ℝ) (b : d → ℝ)
    (w : Y → ℝ) (z : ℂ) :
    let D := diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ) *
      Complex.exp (z * ((Real.log (b i)/2 : ℝ) : ℂ)))
    (∑ a, orbitCoeff X R q b a * Complex.exp (z*(orbitExponent w b a:ℂ))) =
      ∑ y, (q:ℂ)*Complex.exp (z*(Real.log (w y):ℂ))*(X*D*R y*D).trace := by
  intro D
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro y _
  rw [trace_diagonal_pair]
  simp only [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  dsimp only [orbitCoeff,orbitExponent,Nonadditivity.SMFiniteTilt.logRoot,Nonadditivity.SMFiniteTilt.invRoot]
  simp only [Complex.ofReal_add,mul_add,Complex.exp_add]
  ring
