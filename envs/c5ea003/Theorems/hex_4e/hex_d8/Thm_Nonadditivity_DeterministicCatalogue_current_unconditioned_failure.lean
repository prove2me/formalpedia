-- Prove2me | Theorems.hex_4e.hex_d8.Thm_Nonadditivity_DeterministicCatalogue_current_unconditioned_failure
-- name    : Nonadditivity.DeterministicCatalogue.current_unconditioned_failure
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:24:19.636412+00:00
-- url     : https://prove2.me/theorems/4ed8407b-50d7-5359-83a7-7263f4e5c7c9
-- title:
--   Any of the three physical tests can fail on at most 3/b of all alternating
-- statement:
--   Any of the three physical tests can fail on at most 3/b of all alternating
--   forms. Nonsingularity is accounted for separately.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CatalogueCurrentFrequency.lean#L18-L88

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_61.hex_a2.Def_CapacityGap_CatalogueCharacteristic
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

/-! Count the union of the norm, mask-completion and list failures under
conditioning on nonsingularity. The application supplies the norm tail. -/

open Nonadditivity
open Nonadditivity.DeterministicCatalogue
open Finset RandomForm DeterministicFrequency
open scoped Classical Matrix.Norms.L2Operator

theorem Nonadditivity.DeterministicCatalogue.current_unconditioned_failure {p b : ℕ} [Fact p.Prime]
    (big : 336 ≤ Real.log (p:ℝ)) (large : 400 ≤ b) (even : Even b)
    {α l : ℝ} (ha : α ∈ Set.Icc 0 1) (hl : l ∈ Set.Icc 0 1) :
    (((univ.filter (fun J : Forms p b => ¬CurrentPasses α l J)).card:ℝ) /
      Fintype.card (Forms p b)) ≤ 3*(b:ℝ)⁻¹ := by sorry
