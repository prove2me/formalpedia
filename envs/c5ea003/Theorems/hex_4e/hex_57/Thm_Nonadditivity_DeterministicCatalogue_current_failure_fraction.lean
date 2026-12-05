-- Prove2me | Theorems.hex_4e.hex_57.Thm_Nonadditivity_DeterministicCatalogue_current_failure_fraction
-- name    : Nonadditivity.DeterministicCatalogue.current_failure_fraction
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:24:41.198009+00:00
-- url     : https://prove2.me/theorems/4e57254e-309b-5288-a4df-232f1642708f
-- title:
--   Among nonsingular forms, the exceptional fraction satisfies the catalogue
-- statement:
--   Among nonsingular forms, the exceptional fraction satisfies the catalogue
--   bound. This estimate holds simultaneously for arbitrary weighted row laws at the 336 cutoff.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CatalogueCurrentFrequency.lean#L90-L134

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

theorem Nonadditivity.DeterministicCatalogue.current_failure_fraction {p b : ℕ} [Fact p.Prime] (big : 336 ≤ Real.log (p:ℝ))
    (large : 400 ≤ b) (even : Even b) {α l : ℝ} (ha : α ∈ Set.Icc 0 1)
    (hl : l ∈ Set.Icc 0 1) :
    let N := (ChartCore.singular (ZMod p) b)ᶜ
    (((N.filter (fun J => ¬CurrentPasses α l J)).card:ℝ)/N.card) ≤ 8/Real.sqrt b := by sorry
