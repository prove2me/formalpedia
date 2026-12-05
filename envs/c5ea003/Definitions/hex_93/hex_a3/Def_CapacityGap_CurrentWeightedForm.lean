-- Prove2me | Definitions.hex_93.hex_a3.Def_CapacityGap_CurrentWeightedForm
-- name    : CapacityGap_CurrentWeightedForm
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:14:03.252538+00:00
-- url     : https://prove2.me/theorems/93a33c69-22de-502f-8261-f4c3fbe2d3c1
-- title:
--   Product-of-row-distributions test for Schur complements at ln(p) ≥ 336
-- statement:
--   Product-of-row-distributions test for Schur complements at ln(p) ≥ 336.
--
--   Uniform in all row laws, including laws conditioned on previous answers. A coloring records a core, added coordinates, and queried coordinates. The matrix acts in the natural order on each of these sets. The simultaneous norm, mean nullity, and weighted row tests.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/CurrentWeightedForm.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_df.hex_fe.Def_CapacityGap_CatalogueSharpForm
import Definitions.hex_08.hex_c1.Def_CapacityGap_NonadditiveListForms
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

/-! Product-of-row-distributions test for Schur complements at ln(p) ≥ 336. -/
noncomputable section
namespace Nonadditivity.NonadditiveList
open Finset SchurRectangle RandomForm
open scoped Classical

/-- Uniform in all row laws, including laws conditioned on previous answers. -/
def WeightedRecovers {X Y : Type*} [Fintype X] [Fintype Y] {q : ℕ}
    (f : Fin q → X → Y) (p B : ℕ) : Prop :=
  ∀ ν : Fin q → Y → ℝ, (∀ i y, 0 ≤ ν i y) → (∀ i, ∑ y, ν i y = 1) →
    (univ.filter fun x => (2*(p:ℝ)^(-0.93:ℝ))^q ≤ ∏ i, ν i (f i x)).card ≤ B

def weightedRankCutoff (p : ℕ) : ℕ := ⌈200*(p:ℝ)/Real.log p⌉₊

def weightedWordCutoff (p : ℕ) : ℕ := p ^ weightedRankCutoff p

/-- A coloring records a core, added coordinates, and queried coordinates.
The matrix acts in the natural order on each of these sets. -/
def OnWeightedForm {p m : ℕ} [Fact p.Prime] (J : UpperPairs (Fin m) → ZMod p) (B : ℕ) : Prop :=
  ∀ a : Fin m → Fin 4,
    0.47 * (m : ℝ) ≤ (positions a 2).card →
    ((positions a 1).card : ℝ) * Real.log p ≤ 7.515 * m →
    IsUnit (coreDet J (positions a 0)) →
    WeightedRecovers (fun i x => ((residual J (positions a 2) (positions a 1)
      (positions a 0)).toLin' x) i) p B

def weightedExceptional (p m : ℕ) [Fact p.Prime] : Finset (UpperPairs (Fin m) → ZMod p) :=
  univ.filter fun J => ¬OnWeightedForm J (weightedWordCutoff p)

end Nonadditivity.NonadditiveList
namespace Nonadditivity.DeterministicCatalogue
open DeterministicFrequency
open scoped Matrix.Norms.L2Operator

/-- The simultaneous norm, mean nullity, and weighted row tests. -/
def CurrentPasses {p b : ℕ} [Fact p.Prime] (α l : ℝ) (J : Forms p b) : Prop :=
  ‖RandomMoment.radialOperator J α‖ ≤ sharpNormThreshold p b α ∧
  NonadditiveMeanRadicalProbability.meanRadical J l ≤ Real.sqrt b ∧
  NonadditiveList.OnWeightedForm J (NonadditiveList.weightedWordCutoff p)

end Nonadditivity.DeterministicCatalogue


