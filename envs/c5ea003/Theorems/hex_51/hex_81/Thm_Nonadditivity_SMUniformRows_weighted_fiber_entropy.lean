-- Prove2me | Theorems.hex_51.hex_81.Thm_Nonadditivity_SMUniformRows_weighted_fiber_entropy
-- name    : Nonadditivity.SMUniformRows.weighted_fiber_entropy
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:51.072497+00:00
-- url     : https://prove2.me/theorems/51812238-52f6-5aa9-abca-d76856aa10af
-- title:
--   Except for at most B words, the sum of the row surprisals exceeds
-- statement:
--   Except for at most B words, the sum of the row surprisals exceeds
--   q times the threshold. Summing over the fiber gives its mean row entropy.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMWeightedFiber.lean#L11-L77

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_93.hex_a3.Def_CapacityGap_CurrentWeightedForm
import Definitions.hex_cb.hex_e1.Def_CapacityGap_SMUniformRowsQuantum
import Mathlib.Algebra.BigOperators.Field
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
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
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

/-! The product-likelihood recovery estimate applied to the true posterior row laws. -/

open Nonadditivity
open Nonadditivity.SMUniformRows
open Finset Entropy PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] {q p B : ℕ}

theorem Nonadditivity.SMUniformRows.weighted_fiber_entropy (big : 336 ≤ Real.log p) (hp : 0 < p)
    (f : Fin q → X → Y) (recovers : NonadditiveList.WeightedRecovers f p B) (u : Finset X) :
    (0.93*Real.log p-Real.log 2) * q * ((u.card:ℝ)-B) ≤
      (u.card:ℝ) * ∑ i, shannon (prob (fun _ => 1) u (f i)) := by sorry
