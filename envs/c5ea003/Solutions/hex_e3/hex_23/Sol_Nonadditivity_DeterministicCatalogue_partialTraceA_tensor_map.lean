-- Prove2me | solution 1 for Nonadditivity.DeterministicCatalogue.partialTraceA_tensor_map
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:12:43.072193+00:00
-- url     : https://prove2.me/submissions/93e91b40-22b8-41ab-869f-aca6578b87db

import Definitions.hex_1a.hex_1b.Def_CapacityGap_DeterministicExceptional
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Matrix utilities

Matrix helper definitions for finite-dimensional QIT. The partial trace names
follow the source notation `Tr_A` and `Tr_B`: `partialTraceA` traces out the
`A` system and leaves the `B` system, while `partialTraceB` traces out `B` and
leaves `A` [Wilde2011Qst, qit-notes.tex:7690-7706].

The partial transpose names follow the same subsystem convention on product
indices: `partialTransposeA` transposes only the `A` indices and
`partialTransposeB` transposes only the `B` indices, matching the product-basis
PPT convention [Horodecki2007Entanglement, ent-review-last.tex:2234-2290].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section





variable {a : Type u} {b : Type v}













/-- `Tr_A` is additive. -/
theorem partialTraceA_add [Fintype a] (X Y : CMatrix (Prod a b)) :
    partialTraceA (X + Y) = partialTraceA X + partialTraceA Y := by
  ext j j'; simp [partialTraceA, Finset.sum_add_distrib]































































/-- Taking `Tr_A` of a Kronecker product leaves the second factor scaled by
the trace of the first factor [Wilde2011Qst, qit-notes.tex:7754-7762]. -/
theorem partialTraceA_kronecker [Fintype a] (M : CMatrix a) (N : CMatrix b) :
    partialTraceA (a := a) (b := b) (Matrix.kronecker M N) = matrixScale M.trace N := by
  ext j j'
  simp [partialTraceA, matrixScale, Matrix.trace, Matrix.kronecker,
    Matrix.kroneckerMap_apply, Finset.sum_mul]













end

end QIT



/-! Exceptional quantum outputs in the deterministic catalogue argument.
Entropy and mutual information in this file are measured in bits. -/

noncomputable section
namespace Nonadditivity.DeterministicCatalogue
open scoped BigOperators



open Channels Entropy StateEnsembles
open scoped Kronecker

variable {A B E G K H : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [Fintype K] [Fintype H]

private theorem partialTraceA_zero (a b : Type*) [Fintype a] :
    QIT.partialTraceA (a := a) (b := b) 0 = 0 := by
  ext i j
  simp [QIT.partialTraceA]















open RegularizedHolevo



end Nonadditivity.DeterministicCatalogue

end

/-! Exceptional quantum outputs in the deterministic catalogue argument.
Entropy and mutual information in this file are measured in bits. -/


open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open scoped BigOperators



open Channels Entropy StateEnsembles
open scoped Kronecker

variable {A B E G K H : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G] [Fintype K] [Fintype H]

omit [DecidableEq E] [DecidableEq G] in

theorem solution (T : KrausChannel A E K) (S : KrausChannel B G H)
    (X : Matrix (A × B) (A × B) ℂ) :
    QIT.partialTraceA ((T.tensor S).map X) = S.map (QIT.partialTraceA X) := by
  induction X using Matrix.induction_on' with
  | h_zero =>
    rw [KrausChannel.map_zero, partialTraceA_zero E G, partialTraceA_zero A B, KrausChannel.map_zero]
  | h_add X Y hX hY => simp only [KrausChannel.map_add, QIT.partialTraceA_add, hX, hY]
  | h_std_basis i j x =>
    obtain ⟨a, b⟩ := i
    obtain ⟨a', b'⟩ := j
    rw [← mul_one x, ← Matrix.single_kronecker_single, KrausChannel.tensor_map]
    let U := Matrix.single a a' x
    let V := Matrix.single b b' (1 : ℂ)
    change QIT.partialTraceA (Matrix.kronecker (T.map U) (S.map V)) =
      S.map (QIT.partialTraceA (Matrix.kronecker U V))
    rw [QIT.partialTraceA_kronecker (T.map U) (S.map V),
      QIT.partialTraceA_kronecker U V, KrausChannel.trace_map]
    exact (S.map_smul _ _).symm
