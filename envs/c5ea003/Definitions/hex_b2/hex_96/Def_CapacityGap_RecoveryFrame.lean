-- Prove2me | Definitions.hex_b2.hex_96.Def_CapacityGap_RecoveryFrame
-- name    : CapacityGap_RecoveryFrame
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:12:10.676001+00:00
-- url     : https://prove2.me/theorems/b2966a6e-2769-50cf-84d6-b8514f6179e4
-- title:
--   Data used by Schur recovery on one prescribed form
-- statement:
--   Data used by Schur recovery on one prescribed form. The dimension,
--   physical input basis and fixed bound on the list of possible words are
--   independent of the number of channel uses.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/RecoveryFrame.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_a4.hex_a0.Def_CapacityGap_ColorGeometry
import Definitions.hex_44.hex_48.Def_CapacityGap_LocalChart
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Data used by Schur recovery on one prescribed form. The dimension,
physical input basis and fixed bound on the list of possible words are
independent of the number of channel uses. -/

noncomputable section
namespace Nonadditivity.LocalChart

open Finset CoreTensor ColorGeometry SchurRectangle
open scoped Classical

structure RecoveryFrame (p m : ℕ) [Fact p.Prime] where
  J : RandomForm.UpperPairs (Fin m) → ZMod p
  R : Type
  [finite : Fintype R]
  [decEq : DecidableEq R]
  [nonempty : Nonempty R]
  two_ne_zero : (2 : ZMod p) ≠ 0
  regular_form : (ChartCore.matrix J).toBilin'.Nondegenerate
  physical : Representation (ChartCore.matrix J).toBilin' R
  cardinality : Fintype.card (Fin m → ZMod p) = Fintype.card R * Fintype.card R
  C : (Fin m → Bool) → Finset (Fin m)
  contains : ∀ b, Collision.trueSites b ⊆ C b
  core_regular : ∀ b, CoreCompletion.radical (ChartCore.matrix J).toBilin'
    (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin m)) (C b)) = ⊥
  wordCount : ℕ
  wordCount_pos : 0 < wordCount
  lists : ∀ a ∈ regular p m, ∀ Z : Fin (positions a 2).card → Finset (ZMod p),
    (∀ i, (Z i).card ≤ ⌈(p : ℝ)^((7 : ℝ)/8)⌉₊) →
    (univ.filter fun x : Fin (positions a 1).card → ZMod p =>
      (schur (coords a 2) (coords a 1) (coords a 0) J).toLin' x ∈
        ListRecovery.agreeing Z (scheme (ZMod p) a).threshold).card ≤ wordCount

attribute [instance] RecoveryFrame.finite RecoveryFrame.decEq RecoveryFrame.nonempty

variable {p m g : ℕ} [Fact p.Prime]





end Nonadditivity.LocalChart


