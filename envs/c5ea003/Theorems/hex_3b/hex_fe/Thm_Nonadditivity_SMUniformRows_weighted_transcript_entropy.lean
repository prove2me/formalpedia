-- Prove2me | Theorems.hex_3b.hex_fe.Thm_Nonadditivity_SMUniformRows_weighted_transcript_entropy
-- name    : Nonadditivity.SMUniformRows.weighted_transcript_entropy
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:26:59.243945+00:00
-- url     : https://prove2.me/theorems/3bfe8fe4-89ed-59a8-aa0e-ac385651d82d
-- title:
--   For a uniform word on a nonempty support, the average transcript entropy
-- statement:
--   For a uniform word on a nonempty support, the average transcript entropy
--   over the q^ℓ ordered row tuples is H(Y_R | R).
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMWeightedTranscript.lean#L11-L72

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_93.hex_a3.Def_CapacityGap_CurrentWeightedForm
import Definitions.hex_39.hex_4f.Def_CapacityGap_SMRowTranscript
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

/-! Entropy of the complete answer transcript, conditional on the row tuple. -/

open Nonadditivity
open Nonadditivity.SMUniformRows
open Finset Entropy PosteriorEntropy
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] {q p B : ℕ}

theorem Nonadditivity.SMUniformRows.weighted_transcript_entropy (big : 336 ≤ Real.log p) (hp : 1 < p) (hq : 0 < q)
    (cardY : Fintype.card Y = p) (f : Fin q → X → Y) (recovers : NonadditiveList.WeightedRecovers f p B)
    (s : Finset X) (hs : s.Nonempty) (ℓ : ℕ) (depth : ∀ j<ℓ,p^j*B*p ≤ s.card) :
    (0.93*Real.log p-Real.log 2)*(1-1/(p:ℝ))*(ℓ:ℝ) ≤
      (∑ r : Fin ℓ → Fin q,shannon (prob (fun _ : X => (1:ℝ)) s (answers f r))) / (q:ℝ)^ℓ := by sorry
