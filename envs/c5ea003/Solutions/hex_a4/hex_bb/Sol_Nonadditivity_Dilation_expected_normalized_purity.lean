-- Prove2me | solution 1 for Nonadditivity.Dilation.expected_normalized_purity
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:21:07.729684+00:00
-- url     : https://prove2.me/submissions/e013bf3c-8528-4d40-8c92-16977a4fde59

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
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
import Theorems.hex_48.hex_c6.Thm_Nonadditivity_Dilation_independent_multipliers
import Theorems.hex_88.hex_83.Thm_Nonadditivity_MaskedPurity_parseval

/-! Fourier attenuation for a uniformly dilated interval. -/


open Nonadditivity
open Nonadditivity.Dilation

open Finset
open scoped ComplexConjugate Matrix

variable {p h : ℕ} [Fact p.Prime]

theorem solution {ι d : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype d] [DecidableEq d] [Nonempty d] (hh : 0 < h) (hhp : h ≤ p)
    (W : (ι → ZMod p) → Matrix d d ℂ)
    (hcard : Fintype.card (ι → ZMod p) = Fintype.card d ^ 2)
    (horth : ∀ v z, ((W v)ᴴ * W z).trace = if v = z then (Fintype.card d : ℂ) else 0)
    (ρ : Entropy.DensityMatrix d) (σ : (ι → (ZMod p)ˣ) → Entropy.DensityMatrix d)
    (hfourier : ∀ A v, ((σ A).matrix * W v).trace =
      (∏ i, coefficient h (A i) (v i)) * (ρ.matrix * W v).trace) :
    (∑ A, ((Fintype.card d : ℝ) * (σ A).purity) / (Fintype.card (ZMod p)ˣ : ℝ) ^ Fintype.card ι) =
    ∑ v : ι → ZMod p, (((p : ℝ) - h) / ((h : ℝ) * ((p : ℝ) - 1))) ^
      (Finset.univ.filter (fun i => v i ≠ 0)).card * Complex.normSq (ρ.matrix * W v).trace := by
  classical
  let C : ℝ := Fintype.card (ZMod p)ˣ
  let num := fun v : ι → ZMod p => Complex.normSq (ρ.matrix * W v).trace
  have parseval (A) := MaskedPurity.parseval W hcard horth (σ A)
  simp_rw [parseval, Finset.sum_div, hfourier, Complex.normSq_mul, map_prod]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have distribute (A : ι → (ZMod p)ˣ) :
      ((∏ i, Complex.normSq (coefficient h (A i) (v i))) * num v) / C ^ Fintype.card ι =
      (∏ i, Complex.normSq (coefficient h (A i) (v i)) / C) * num v := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    ring
  change (∑ A : ι → (ZMod p)ˣ,
    ((∏ i, Complex.normSq (coefficient h (A i) (v i))) * num v) / C ^ Fintype.card ι) = _
  simp_rw [distribute]
  rw [← Finset.sum_mul, independent_multipliers hh hhp v]
