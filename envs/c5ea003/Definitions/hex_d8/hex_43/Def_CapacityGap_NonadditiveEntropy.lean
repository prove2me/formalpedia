-- Prove2me | Definitions.hex_d8.hex_43.Def_CapacityGap_NonadditiveEntropy
-- name    : CapacityGap_NonadditiveEntropy
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:12:59.365316+00:00
-- url     : https://prove2.me/theorems/d8438942-dcfc-5d46-bd09-d150639b0e83
-- title:
--   Equality of the one-use Holevo and minimum-output-entropy gaps for the
-- statement:
--   Equality of the one-use Holevo and minimum-output-entropy gaps for the
--   Nonadditive pair itself, including both of its classical output records.
--
--   Each displacement commutes up to a phase with every other displacement. The output action fixes the public record and displaces the quantum output. One-use minimum output von Neumann entropy in bits.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/NonadditiveEntropy.lean

import Definitions.hex_05.hex_e0.Def_CapacityGap_ChartPresentation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_5d.hex_c4.Def_CapacityGap_Dilation
import Definitions.hex_be.hex_82.Def_CapacityGap_NonadditiveEntropyOrbit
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

/-! Equality of the one-use Holevo and minimum-output-entropy gaps for the
Nonadditive pair itself, including both of its classical output records. -/

noncomputable section
namespace Nonadditivity.NonadditiveEntropy

open Channels Entropy
open scoped Classical Matrix Kronecker ComplexConjugate

variable {d e o v G H F k s : Type*} [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e] [Fintype o] [DecidableEq o] [Fintype v] [DecidableEq v]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]
  [Fintype F] [DecidableEq F] [Fintype k] [Fintype s]

/-- Each displacement commutes up to a phase with every other displacement. -/
def CommutesUpToPhase (B : ErrorBasis d G) :=
  ∀ x a, ∃ c : ℂ, Complex.normSq c = 1 ∧
    (B.U x : Matrix d d ℂ) * (B.U a : Matrix d d ℂ) =
      c • ((B.U a : Matrix d d ℂ) * (B.U x : Matrix d d ℂ))



/-- The output action fixes the public record and displaces the quantum output. -/
def flaggedAction (F : Type*) [Fintype F] [DecidableEq F] (B : ErrorBasis d G) (a : G) :=
  BellTensor.tensorUnitary (1 : unitary (Matrix F F ℂ)) (B.U a)









/-- One-use minimum output von Neumann entropy in bits. -/
def minimumEntropyBits (T : KrausChannel d o k) : ℝ := T.minimumEntropy / Real.log 2



variable {p g h : ℕ} [Fact p.Prime] (A : LocalChart.Chart p g)







end Nonadditivity.NonadditiveEntropy


