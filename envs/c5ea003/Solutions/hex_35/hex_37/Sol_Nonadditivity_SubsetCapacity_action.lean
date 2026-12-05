-- Prove2me | solution 1 for Nonadditivity.SubsetCapacity.action
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:27:38.949642+00:00
-- url     : https://prove2.me/submissions/de62227b-6b1b-4fda-97a5-229422198bac

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_99.hex_08.Def_CapacityGap_SubsetCapacity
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

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Concrete finite-dimensional channels

Channels are finite rectangular Kraus families satisfying the actual matrix
completeness equation. Positivity, trace preservation, ancilla positivity,
composition, tensor products and conjugate channels are proved from that data.
No abstract channel-property hypotheses are used to establish these facts.
-/

noncomputable section

namespace Nonadditivity.Channels

open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix
open Nonadditivity.Entropy

variable {ι ο κ μ ν η : Type*}



namespace KrausChannel

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [Fintype κ]












































































end KrausChannel

section Operations

variable [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
variable [Fintype κ] [Fintype μ] [DecidableEq μ] [Fintype ν] [Fintype η]

namespace KrausChannel

















end KrausChannel
end Operations

end Nonadditivity.Channels

end

/-! The physical flagged list channel and its all-blocklength converse. -/
noncomputable section
namespace Nonadditivity.SubsetCapacity
open Entropy Channels RegularizedHolevo
open scoped Matrix ComplexOrder Classical

variable {p h N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]














theorem character {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → Flag p h) (v : ι → ZMod p) :
    (∑ y : Noise L, ZMod.stdAddChar (∑ i, (y i).val * v i))/(Fintype.card (Noise L):ℂ) =
      ∏ i, ListMoment.coefficient h (L i) (v i) := by
  have addchar (s : Finset ι) (f : ι → ZMod p) : ZMod.stdAddChar (∑ i ∈ s, f i) =
      ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s his ih => simp [his,AddChar.map_add_eq_mul,ih]
  simp_rw [addchar]
  rw [←Fintype.prod_sum (fun i (y : ↥(L i).val) => ZMod.stdAddChar (y.val*v i))]
  simp only [ListMoment.coefficient,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,noise_card,Nat.cast_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.sum_coe_sort (L i).val (fun x => ZMod.stdAddChar (x*v i))]
  simp only [mul_comm]
































end Nonadditivity.SubsetCapacity

end

/-! The physical flagged list channel and its all-blocklength converse. -/

open Nonadditivity
open Nonadditivity.SubsetCapacity
open Entropy Channels RegularizedHolevo
open scoped Matrix ComplexOrder Classical

variable {p h N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d]

theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (hh : 0<h) (L : ι → Flag p h)
    (U : (ι → ZMod p) → unitary (Matrix d d ℂ)) (W : (ι → ZMod p) → Matrix d d ℂ)
    (hc : ∀ y v, (U y : Matrix d d ℂ)ᴴ*W v*(U y : Matrix d d ℂ) =
      ZMod.stdAddChar (∑ i, y i*v i) • W v) (X : Matrix d d ℂ) (v : ι → ZMod p) :
    (((conditional hh L U).map X)*W v).trace =
      (∏ i, ListMoment.coefficient h (L i) (v i))*(X*W v).trace := by
  letI := noise_nonempty hh L
  have each (y : ι → ZMod p) :
      ((U y : Matrix d d ℂ)*X*(U y : Matrix d d ℂ)ᴴ*W v).trace =
        ZMod.stdAddChar (∑ i,y i*v i)*(X*W v).trace := by
    calc
      _ = (X*((U y : Matrix d d ℂ)ᴴ*W v*(U y : Matrix d d ℂ))).trace := by
        rw [show (U y : Matrix d d ℂ)*X*(U y : Matrix d d ℂ)ᴴ*W v =
          (U y : Matrix d d ℂ)*(X*((U y : Matrix d d ℂ)ᴴ*W v)) by simp only [Matrix.mul_assoc]]
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [hc]; simp
  simp only [conditional,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,Matrix.sum_mul,
    Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,each,Complex.ofReal_div,Complex.ofReal_one,
    Complex.ofReal_natCast]
  rw [←character L v]
  simp only [←mul_assoc,←Finset.sum_mul,←Finset.mul_sum]
  ring
