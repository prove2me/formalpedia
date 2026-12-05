-- Prove2me | Theorems.hex_4d.hex_0b.Thm_Nonadditivity_NonadditiveList_weighted_color_fraction
-- name    : Nonadditivity.NonadditiveList.weighted_color_fraction
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:23:37.87861+00:00
-- url     : https://prove2.me/theorems/4d0b845b-b066-5d09-9d89-8b750c0f335f
-- title:
--   The independent-image estimate transfers to the actual Schur correction,
-- statement:
--   The independent-image estimate transfers to the actual Schur correction,
--   including when the other entries of the form have been revealed.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CurrentWeightedProbability.lean#L85-L114

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_15.hex_60.Def_CapacityGap_CurrentWeightedProbability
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Sym.Card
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

/-! Every conditional law and every Schur core are quantified inside the
event for a single sampled alternating form. -/

open Nonadditivity
open Nonadditivity.NonadditiveList
open Finset SchurRectangle RandomForm Filter Topology
open scoped Classical

theorem Nonadditivity.NonadditiveList.weighted_color_fraction {p m : ℕ} [Fact p.Prime] (a : Fin m → Fin 4)
    (big : 336 ≤ Real.log (p:ℝ)) (rows : 0.47*(m:ℝ) ≤ (positions a 2).card)
    (cols : ((positions a 1).card:ℝ)*Real.log p ≤ 7.515*m) :
    ((univ.filter fun J : UpperPairs (Fin m) → ZMod p =>
      ¬ WeightedRecovers (fun i x => (residual J (positions a 2) (positions a 1)
        (positions a 0)).toLin' x i) p (weightedWordCutoff p)).card:ℝ) /
      Fintype.card (UpperPairs (Fin m) → ZMod p) ≤ Real.exp (-(p:ℝ)*m/8) := by sorry
