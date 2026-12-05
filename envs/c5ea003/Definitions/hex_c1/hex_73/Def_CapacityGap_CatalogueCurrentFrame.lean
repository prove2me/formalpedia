-- Prove2me | Definitions.hex_c1.hex_73.Def_CapacityGap_CatalogueCurrentFrame
-- name    : CapacityGap_CatalogueCurrentFrame
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:15:01.232076+00:00
-- url     : https://prove2.me/theorems/c173d8a1-19d0-5e9d-839f-fa8e45e913f5
-- title:
--   Core frames for the exact Weyl realizations of the 336 catalogue
-- statement:
--   Core frames for the exact Weyl realizations of the 336 catalogue.
--   The row-query estimate separately receives the sharp list bound on the
--   regular query blocks and arbitrary conditional row laws.
--
--   Physical frame built from the same form and Weyl table as each channel. The structural list field also covers unused colorings, with the alphabet's trivial full-word count. The query estimate uses the separate bound below.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CatalogueCurrentFrame.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_93.hex_a3.Def_CapacityGap_CurrentWeightedForm
import Definitions.hex_8f.hex_34.Def_CapacityGap_DeterministicChannels
import Definitions.hex_b2.hex_96.Def_CapacityGap_RecoveryFrame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Data.Fintype.Basic

/-! Core frames for the exact Weyl realizations of the 336 catalogue.
The row-query estimate separately receives the sharp list bound on the
regular query blocks and arbitrary conditional row laws. -/
noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open Finset LocalChart DeterministicFrequency

variable {p : ℕ} [Fact p.Prime]

 theorem currentCore (a : WeylBlock p) (two : (2:ZMod p) ≠ 0)
    (q : QualitativeParameters.Bounds p) (ok : CurrentPasses q.u q.l (upper p a.form)) :
    ∃ C : (Fin a.size → Bool) → Finset (Fin a.size), (∀ b, Collision.trueSites b ⊆ C b) ∧
      (∀ b, CoreCompletion.radical a.bilinear
        (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin a.size)) (C b)) = ⊥) ∧
      MaskDerivative.mean (NonadditiveMeanCore.added C) q.l ≤ Real.sqrt a.size := by
  have hl : q.l ∈ Set.Icc 0 1 := ⟨by linarith only [q.retention_lo], by linarith only [q.retention_hi]⟩
  obtain ⟨C,inc,reg,h⟩ := NonadditiveMeanCore.complete_of_mean a.bilinear
    (ChartCore.matrix_isAlt _ two).isRefl a.nondegenerate.1 hl ok.2.1
  refine ⟨C,inc,reg,?_⟩
  have one := h 1
  rwa [NonadditiveMeanCore.block_mean C inc, Nat.cast_one, one_mul, one_mul] at one

/-- Physical frame built from the same form and Weyl table as each channel.
The structural list field also covers unused colorings, with the alphabet's
trivial full-word count. The query estimate uses the separate bound below. -/
def currentFrame (a : WeylBlock p) (two : (2:ZMod p) ≠ 0) (q : QualitativeParameters.Bounds p)
    (ok : CurrentPasses q.u q.l (upper p a.form)) : RecoveryFrame p a.size where
  J := upper p a.form
  R := Fin (p^(a.size/2))
  two_ne_zero := two
  regular_form := a.nondegenerate
  physical := a.weyl two
  cardinality := Dilation.word_card p a.size ⟨a.half, by simp [WeylBlock.size,two_mul]⟩
  C := (Nonadditivity.DeterministicCatalogue.currentCore a two q ok).choose
  contains := (Nonadditivity.DeterministicCatalogue.currentCore a two q ok).choose_spec.1
  core_regular := (Nonadditivity.DeterministicCatalogue.currentCore a two q ok).choose_spec.2.1
  wordCount := p^a.size
  wordCount_pos := pow_pos (Fact.out : p.Prime).pos _
  lists := by
    intro c _ D _
    exact (Finset.card_le_univ _).trans (by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
      exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos
        (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin _)))





end Nonadditivity.DeterministicCatalogue


