-- Prove2me | Definitions.hex_47.hex_2d.Def_CapacityGap_NonadditiveMeanRadicalProbability
-- name    : CapacityGap_NonadditiveMeanRadicalProbability
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:12:29.384439+00:00
-- url     : https://prove2.me/theorems/472dfd2b-b83a-5251-9224-49320fe487fa
-- title:
--   The one-use mean-radical predicate of admissibility holds with probability
-- statement:
--   The one-use mean-radical predicate of admissibility holds with probability
--   tending to one, along all dimensions and uniformly in the Bernoulli density.
--
--   The Bernoulli mean of the radical dimension in its supported vector space. All forms satisfying the manuscript's expected-radical bound. Probability, in the uniform law on all alternating forms, that the mean-radical predicate fails.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/NonadditiveMeanRadicalProbability.lean

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_ab.hex_1c.Def_CapacityGap_NonadditiveMeanCore
import Definitions.hex_0e.hex_89.Def_CapacityGap_TrialBounds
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

/-! The one-use mean-radical predicate of admissibility holds with probability
tending to one, along all dimensions and uniformly in the Bernoulli density. -/

noncomputable section
namespace Nonadditivity.NonadditiveMeanRadicalProbability
open Finset Filter RandomForm
open scoped Classical Topology

abbrev Forms (p m : ℕ) := UpperPairs (Fin m) → ZMod p

/-- The Bernoulli mean of the radical dimension in its supported vector space. -/
def meanRadical {p m : ℕ} [Fact p.Prime] (J : Forms p m) (l : ℝ) : ℝ :=
  MaskDerivative.mean (fun b => (Module.finrank (ZMod p) (CoreCompletion.radical
    (ChartCore.matrix J).toBilin' (CoreCompletion.maskSpan (Pi.basisFun (ZMod p) (Fin m))
      (Collision.trueSites b))) : ℝ)) l

/-- All forms satisfying the manuscript's expected-radical bound. -/
def good (p m : ℕ) [Fact p.Prime] (l : ℝ) : Finset (Forms p m) :=
  univ.filter fun J => meanRadical J l ≤ Real.sqrt m

/-- Probability, in the uniform law on all alternating forms, that the
mean-radical predicate fails. -/
def exceptionalFraction (p m : ℕ) [Fact p.Prime] (l : ℝ) : ℝ :=
  ((good p m l)ᶜ.card:ℝ)/Fintype.card (Forms p m)











end Nonadditivity.NonadditiveMeanRadicalProbability


