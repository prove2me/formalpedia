-- Prove2me | solution 1 for Nonadditivity.Collision.collision_in_eigenbasis
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:11:30.297197+00:00
-- url     : https://prove2.me/submissions/9e666fef-5cb2-4170-bdd5-916349f04cfc

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Definitions.hex_fb.hex_da.Def_CapacityGap_CollisionAffinity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-! Umegaki affinity and arbitrary binary acceptance effects in finite dimension. -/
noncomputable section
namespace Nonadditivity.Affinity
open Entropy
open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate InnerProductSpace Matrix.Norms.L2Operator
open WithLp

variable {d : Type*} [Fintype d] [DecidableEq d]










theorem spectral_weights (a : DensityMatrix d) : spectral (basis a) a.weights = a.matrix :=
  a.positive.isHermitian.spectral_theorem.symm





theorem root_sq (a : DensityMatrix d) : root a * root a = a.matrix := by
  unfold root spectral
  rw [← map_mul, Matrix.diagonal_mul_diagonal, ← spectral_weights a]
  apply congrArg (Unitary.conjStarAlgAut ℂ _ _)
  congr 1
  funext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (a.weights_nonneg i)]
















































end Nonadditivity.Affinity

end

/-! The physical sandwiched collision trace in the conditional entropy bound. -/

open Nonadditivity
open Nonadditivity.Collision
open Channels Filter
open scoped Matrix MatrixOrder ComplexOrder Topology

theorem solution {d : Type*} [Fintype d] [DecidableEq d]
    (a b : Entropy.DensityMatrix d) :
    relativeSquare b.weights
      ((Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) (Affinity.basis b)).symm a.matrix) =
      Affinity.collision a b := by
  let C := Unitary.conjStarAlgAut ℂ (Matrix d d ℂ) (Affinity.basis b)
  let r (i : d) := (Real.sqrt (Real.sqrt (b.weights i)))⁻¹
  let R := Matrix.diagonal (fun i => (r i : ℂ))
  let J := C R
  let H := Affinity.root a
  have tr (A : Matrix d d ℂ) : (C A).trace = A.trace := by
    dsimp only [C]
    rw [Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,Matrix.one_mul]
  have hs : J*J = Affinity.invRoot b := by
    change C R * C R = C (Matrix.diagonal _)
    rw [← map_mul]
    congr 1
    rw [show R*R = Matrix.diagonal (fun i => (r i : ℂ)*(r i : ℂ)) from Matrix.diagonal_mul_diagonal _ _]
    congr 1
    ext i
    change (r i:ℂ)*(r i:ℂ) = ↑((Real.sqrt (b.weights i))⁻¹)
    rw [← Complex.ofReal_mul]
    apply congrArg Complex.ofReal
    rw [← sq]
    simp only [r,inv_pow,Real.sq_sqrt (Real.sqrt_nonneg _)]
  have ha : H*H = a.matrix := Affinity.root_sq a
  change ((R*C.symm a.matrix*R)*(R*C.symm a.matrix*R)).trace.re =
    ((H*Affinity.invRoot b*H)*(H*Affinity.invRoot b*H)).trace.re
  rw [← tr ((R*C.symm a.matrix*R)*(R*C.symm a.matrix*R))]
  simp only [map_mul,StarAlgEquiv.apply_symm_apply]
  change ((J*a.matrix*J)*(J*a.matrix*J)).trace.re = _
  rw [←ha, ←hs]
  let X := J*H
  let Y := H*J
  have xy : X*Y = J*(H*H)*J := by simp only [X,Y,Matrix.mul_assoc]
  have yx : Y*X = H*(J*J)*H := by simp only [X,Y,Matrix.mul_assoc]
  rw [←xy,←yx]
  have rotate : (X*Y)*(X*Y) = X*(Y*(X*Y)) := by simp only [Matrix.mul_assoc]
  rw [rotate,Matrix.trace_mul_comm X]
  simp only [Matrix.mul_assoc]
