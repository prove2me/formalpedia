-- Prove2me | solution 1 for Nonadditivity.AxisSpectrum.eigen
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:05:29.735192+00:00
-- url     : https://prove2.me/submissions/7c3f4ccc-b3e2-4ba8-a03d-4d3d09f77107

import Definitions.hex_8b.hex_9b.Def_CapacityGap_AxisSpectrum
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

/-! Spectral projections for a nonzero cyclic residual Weyl axis. -/
noncomputable section
namespace Nonadditivity.AxisSpectrum
open CoreTensor
open scoped Classical Matrix Kronecker ComplexOrder MatrixOrder
variable {p : ℕ} [Fact p.Prime] {V R : Type*} [AddCommGroup V] [Module (ZMod p) V]
  [DecidableEq V] [Fintype R] [DecidableEq R]
variable (B : LinearMap.BilinForm (ZMod p) V) (X : Representation B R) (ha : B.IsAlt) (v : V)







include ha in
private theorem same_axis (j k : ZMod p) : X.W (j • v)*X.W (k • v) = X.W ((j+k) • v) := by
  simp [X.mul,ha v,add_smul]

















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

theorem solution (j x : ZMod p) :
    X.W (j • v)*projection B X v x = ZMod.stdAddChar (x*j) • projection B X v x := by
  unfold projection
  rw [Matrix.mul_sum,Finset.smul_sum]
  simp only [Matrix.mul_smul,same_axis B X ha v]
  let f (k : ZMod p) := (ZMod.stdAddChar (x*j)*coeff x k) • X.W (k • v)
  have he (k : ZMod p) : coeff x k = ZMod.stdAddChar (x*j)*coeff x (j+k) := by
    simp only [coeff]
    rw [mul_left_comm,←AddChar.map_add_eq_mul]
    congr 2
    ring
  calc
    _ = ∑ k : ZMod p, f (j+k) := Finset.sum_congr rfl (fun k _ => by rw [he k])
    _ = ∑ k : ZMod p, f k := Equiv.sum_comp (Equiv.addLeft j) f
    _ = _ := by simp only [f,smul_smul]
