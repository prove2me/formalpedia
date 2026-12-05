-- Prove2me | solution 1 for Nonadditivity.AxisSpectrum.mul_projection
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:08:09.117437+00:00
-- url     : https://prove2.me/submissions/adc78de7-4760-4cd9-af06-bd1a53991a96

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic
import Theorems.hex_b7.hex_0e.Thm_Nonadditivity_AxisSpectrum_eigen

/-! Spectral projections for a nonzero cyclic residual Weyl axis. -/
noncomputable section
namespace Nonadditivity.AxisSpectrum
open CoreTensor
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V R : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq V] [Fintype R] [DecidableEq R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)





private theorem sum_char (k : ZMod p) :
    ∑ j : ZMod p, ZMod.stdAddChar (k*j) = if k=0 then (p:ℂ) else 0 := by
  by_cases h : k=0
  · simp [h]
  · rw [if_neg h]
    let ψ := ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.mulLeft k)
    change ∑ j : ZMod p, ψ j=0
    apply AddChar.sum_eq_zero_iff_ne_zero.mpr
    intro hz
    apply h
    apply ZMod.injective_stdAddChar
    have he : ψ 1=1 := by simp [hz]
    simpa [ψ] using he



















end Nonadditivity.AxisSpectrum

end

/-! Spectral projections for a nonzero cyclic residual Weyl axis. -/

open Nonadditivity
open Nonadditivity.AxisSpectrum
open CoreTensor
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V R : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq V] [Fintype R] [DecidableEq R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)
include ha

theorem solution (x y : ZMod p) :
    projection B X v x * projection B X v y = if x=y then projection B X v y else 0 := by
  rw [projection,Matrix.sum_mul]
  simp only [Matrix.smul_mul,eigen B X ha v,smul_smul,←Finset.sum_smul]
  have h (j : ZMod p) : coeff x j*ZMod.stdAddChar (y*j) =
      (p:ℂ)⁻¹*ZMod.stdAddChar ((y-x)*j) := by
    rw [coeff,mul_assoc,←AddChar.map_add_eq_mul]
    congr 2
    ring
  simp only [h,←Finset.mul_sum,sum_char]
  by_cases e : x=y
  · subst y; simp [(Fact.out : p.Prime).ne_zero]
  · simp [e,sub_ne_zero.mpr (Ne.symm e)]
