-- Prove2me | solution 1 for Nonadditivity.SMFiniteTilt.orbit_polynomial_derivative
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:25:18.901505+00:00
-- url     : https://prove2.me/submissions/9314b9ed-c407-48d5-95cf-c0cc1bf29557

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
    (hb : ∀ i, 0 ≤ b i) (w : Y → ℝ)
    (avg : ∀ i j, (q:ℂ) * ∑ y, R y i j = diagonal (fun i => (b i : ℂ)) i j)
    (geom : ∀ f : ℝ → ℝ, (∑ i, X i i * (f (b i) : ℂ)) = ∑ i, (b i : ℂ) * (f (b i) : ℂ)) :
    let Z := diagonal (fun i => (((Real.sqrt (b i))⁻¹ : ℝ) : ℂ))
    (∑ a, orbitCoeff X R q b a * (orbitExponent w b a : ℂ)).re =
      (∑ y, (q*(X*Z*R y*Z).trace.re)*Real.log (w y)) + ∑ i, b i*Real.log (b i) := by
  intro Z
  let k (i j : d) : ℂ := X i j * Nonadditivity.SMFiniteTilt.invRoot (b i) * Nonadditivity.SMFiniteTilt.invRoot (b j)
  let l (i j : d) : ℂ := k i j * ((Nonadditivity.SMFiniteTilt.logRoot (b i) + Nonadditivity.SMFiniteTilt.logRoot (b j) : ℝ) : ℂ)
  let s (y : Y) (i j : d) : ℂ := (q:ℂ)*R y j i*k i j
  have split (a : Y×d×d) : orbitCoeff X R q b a*(orbitExponent w b a:ℂ) =
      s a.1 a.2.1 a.2.2*(Real.log (w a.1):ℂ) + q*R a.1 a.2.2 a.2.1*l a.2.1 a.2.2 := by
    dsimp only [orbitCoeff,orbitExponent,s,l,k]; push_cast; ring
  have weighted (y : Y) : (∑ i, ∑ j, s y i j) = (q:ℂ)*(X*Z*R y*Z).trace := by
    rw [trace_diagonal_pair]
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by dsimp [s,k,Nonadditivity.SMFiniteTilt.invRoot]; ring
  have spectral (i : d) : (b i : ℂ)*l i i = X i i * (Real.log (b i) : ℂ) := by
    calc
      _ = X i i * (((b i:ℂ)*Nonadditivity.SMFiniteTilt.invRoot (b i)*Nonadditivity.SMFiniteTilt.invRoot (b i))*(Real.log (b i):ℂ)) := by
        dsimp [l,k,Nonadditivity.SMFiniteTilt.logRoot]; push_cast; ring
      _ = _ := by rw [root_support (hb i)]; split_ifs with h <;> simp [*]
  simp_rw [split]
  rw [Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  simp_rw [←Finset.sum_mul,weighted]
  rw [average_kernel R q b avg l,sum_congr rfl fun i _ => spectral i,geom Real.log]
  simp only [Complex.add_re,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_mul,sub_zero]
