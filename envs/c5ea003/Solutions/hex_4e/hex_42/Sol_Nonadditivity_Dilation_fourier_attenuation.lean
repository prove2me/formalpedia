-- Prove2me | solution 1 for Nonadditivity.Dilation.fourier_attenuation
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:16:04.701845+00:00
-- url     : https://prove2.me/submissions/d462d252-502c-4c16-b0db-193d0792346a

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_94.hex_4b.Def_CapacityGap_DilationMoment
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

/-! Fourier attenuation for a uniformly dilated interval. -/

noncomputable section
namespace Nonadditivity.Dilation

open Finset
open scoped ComplexConjugate Matrix

variable {p h : ℕ} [Fact p.Prime]



private theorem conjugate_character (x : ZMod p) :
    conj (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj _).symm

private theorem character_orthogonality (hhp : h ≤ p) (v : ZMod p) (hv : v ≠ 0)
    (i j : Fin h) :
    (∑ a : ZMod p, ZMod.stdAddChar (v * (a * (i.val : ZMod p))) *
      conj (ZMod.stdAddChar (v * (a * (j.val : ZMod p))))) =
      if j = i then (p : ℂ) else 0 := by
  have diff (a : ZMod p) :
      v * (a * (i.val : ZMod p)) + -(v * (a * (j.val : ZMod p))) =
        a * (v * ((i.val : ZMod p) - (j.val : ZMod p))) := by ring
  simp_rw [conjugate_character, ← AddChar.map_add_eq_mul, diff]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p)]
  have casts : (i.val : ZMod p) = (j.val : ZMod p) ↔ i = j := by
    refine ⟨fun eq => Fin.ext ?_, fun eq => congrArg (fun k : Fin h => (k.val : ZMod p)) eq⟩
    simpa only [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hhp),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hhp)] using congrArg ZMod.val eq
  simp [hv, sub_eq_zero, casts, eq_comm]







end Nonadditivity.Dilation

end

/-! Fourier attenuation for a uniformly dilated interval. -/


open Nonadditivity
open Nonadditivity.Dilation

open Finset
open scoped ComplexConjugate Matrix

variable {p h : ℕ} [Fact p.Prime]

theorem solution (hh : 0 < h) (hhp : h ≤ p) (v : ZMod p) (hv : v ≠ 0) :
    (∑ a : (ZMod p)ˣ, Complex.normSq (coefficient h a v)) /
        (Fintype.card (ZMod p)ˣ : ℝ) = ((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1)) := by
  classical
  let f (a : ZMod p) := ∑ i : Fin h, ZMod.stdAddChar (v * (a * (i.val : ZMod p)))
  have complete : (∑ a : ZMod p, Complex.normSq (f a)) = (h : ℝ) * p := by
    apply Complex.ofReal_injective
    push_cast
    simp only [f, ← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod p))),
      character_orthogonality hhp v hv]
    simp
  have units_sum : (∑ a : (ZMod p)ˣ, Complex.normSq (f (a : ZMod p))) =
      ∑ a : {a : ZMod p // a ≠ 0}, Complex.normSq (f a.val) :=
    unitsEquivNeZero.sum_comp (fun a : {a : ZMod p // a ≠ 0} => Complex.normSq (f a.val))
  have remove_zero := Fintype.sum_eq_add_sum_subtype_ne (fun a => Complex.normSq (f a)) 0
  have at_zero : f 0 = (h : ℂ) := by simp [f]
  rw [complete, at_zero, Complex.normSq_natCast, ← units_sum] at remove_zero
  have unit_value : (∑ a : (ZMod p)ˣ, Complex.normSq (f (a : ZMod p))) =
      (h : ℝ) * p - h^2 := by linarith only [remove_zero]
  simp only [coefficient, Complex.normSq_div, Complex.normSq_natCast, ← Finset.sum_div]
  change ((∑ a : (ZMod p)ˣ, Complex.normSq (f (a : ZMod p))) / _) / _ = _
  rw [unit_value, Fintype.card_units, ZMod.card, Nat.cast_sub (Fact.out : p.Prime).one_le]
  have nh : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
  have np : (p : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fact.out : p.Prime).one_lt.ne')
  push_cast
  field_simp
