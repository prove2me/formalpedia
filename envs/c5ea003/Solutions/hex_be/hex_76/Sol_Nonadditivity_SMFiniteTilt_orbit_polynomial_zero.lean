-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.orbit_polynomial_zero
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:48.181454+00:00
-- url     : https://prove2.me/submissions/8a81dc5a-e6f3-4082-a7bd-828321e31ae7

import Mathlib.Analysis.Convex.Slope
import Definitions.hex_1b.hex_07.Def_CapacityGap_SMFiniteTiltPolynomial
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The value and derivative of the finite displacement polynomial at zero. -/

noncomputable section
namespace Nonadditivity.SMFiniteTilt
open Finset Matrix Complex
open scoped Matrix ComplexOrder
variable {d Y : Type*} [Fintype d] [DecidableEq d] [Fintype Y]
local notation "Mat" => Matrix d d ℂ








private theorem average_kernel (R : Y → Mat) (q : ℝ) (b : d → ℝ)
    (avg : ∀ i j, (q:ℂ) * ∑ y, R y i j = diagonal (fun i => (b i : ℂ)) i j)
    (k : d → d → ℂ) :
    (∑ y, ∑ i, ∑ j, (q : ℂ)*R y j i*k i j) = ∑ i, (b i : ℂ)*k i i := by
  classical
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, Matrix.diagonal (fun i => (b i : ℂ)) j i * k i j := by
      apply sum_congr rfl
      intro j _
      rw [←sum_mul,←mul_sum,avg]
    _ = _ := by simp [Matrix.diagonal]

private theorem root_support {x : ℝ} (hx : 0 ≤ x) :
    (x:ℂ) * Nonadditivity.SMFiniteTilt.invRoot x * Nonadditivity.SMFiniteTilt.invRoot x = (if x = 0 then 0 else 1 : ℂ) := by
  by_cases h : x = 0
  · simp [h,Nonadditivity.SMFiniteTilt.invRoot]
  rw [if_neg h]
  dsimp [Nonadditivity.SMFiniteTilt.invRoot]
  norm_cast
  have hs := (Real.sqrt_pos.mpr (lt_of_le_of_ne hx (Ne.symm h))).ne'
  field_simp [hs]
  exact (Real.sq_sqrt hx).symm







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
    (hb : ∀ i, 0 ≤ b i) (mass : ∑ i, b i = 1)
    (avg : ∀ i j, (q:ℂ) * ∑ y, R y i j = diagonal (fun i => (b i : ℂ)) i j)
    (geom : ∀ f : ℝ → ℝ, (∑ i, X i i * (f (b i) : ℂ)) = ∑ i, (b i : ℂ) * (f (b i) : ℂ)) :
    ∑ a, orbitCoeff X R q b a = 1 := by
  simp only [Fintype.sum_prod_type,orbitCoeff,average_kernel R q b avg]
  let f (x : ℝ) : ℝ := if x = 0 then 0 else 1
  have sf (i : d) : (b i : ℂ)*(X i i*Nonadditivity.SMFiniteTilt.invRoot (b i)*Nonadditivity.SMFiniteTilt.invRoot (b i)) =
      X i i*(f (b i):ℂ) := by
    rw [show (b i : ℂ)*(X i i*Nonadditivity.SMFiniteTilt.invRoot (b i)*Nonadditivity.SMFiniteTilt.invRoot (b i)) =
      X i i*((b i : ℂ)*Nonadditivity.SMFiniteTilt.invRoot (b i)*Nonadditivity.SMFiniteTilt.invRoot (b i)) by ring,root_support (hb i)]
    by_cases hi : b i = 0 <;> simp [f,hi]
  rw [sum_congr rfl fun i _ => sf i,geom f]
  norm_cast
  convert mass using 1
  exact sum_congr rfl fun i _ => by by_cases hi : b i = 0 <;> simp [f,hi]
