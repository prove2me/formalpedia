-- Prove2me | Theorems.hex_86.hex_6c.Thm_Nonadditivity_SMFiniteCompletion_enlarged_mask
-- name    : Nonadditivity.SMFiniteCompletion.enlarged_mask
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:52:07.397703+00:00
-- url     : https://prove2.me/theorems/866cbbde-808f-5cc6-875f-de9263e91864
-- title:
--   The finite gain and query divergence bounds for the actual output of a fixed input on N coordinates
-- statement:
--   The finite gain and query divergence bounds for the actual output of a fixed input on N coordinates.
--   The parameter c bounds the expected added fraction (1/√m in the SM).
--   The query average divides by the mean number of eligible sites.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteCompletion.lean#L57-L147

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Convex.Slope
import Definitions.hex_ab.hex_1c.Def_CapacityGap_NonadditiveMeanCore
import Definitions.hex_e1.hex_e4.Def_CapacityGap_QueryLaw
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
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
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

/-! Finite entropy increments for a completed mask (SM Lemma S10). -/

open Nonadditivity
open Entropy PhysicalSprinkling NonadditiveMeanCore QueryAccounting SprinkledMask MaskDerivative
open scoped Classical Matrix

theorem Nonadditivity.SMFiniteCompletion.enlarged_mask {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    {l t c : ℝ} (hN : 0 < N) (hl : 0 < l) (hl' : l < 1)
    (ht : 0 < t) (ht' : 2*t ≤ 1) (cost : mean (added C) l ≤ N*c)
    (hasQuery : 0 < average C l t (fun _ _ _ => 1)) :
    let h := fun s => mean (deficit P ρ) s / (N * Real.log 2)
    let A := sprinkled (deficit P ρ) (fun b => bits (C b)) l
    let mask := fun b u => joinMask (bits (C b)) u
    let D := fun b u i => Affinity.relativeEntropy
      (state P ρ (Function.update (mask b u) i true)) (state P ρ (mask b u))
    let meanD := average C l t D / average C l t (fun _ _ _ => 1) / Real.log 2
    let θ := (1-l)*t
    θ * deriv h l - c*Real.logb 2 p ≤ (A t-A 0)/(N*Real.log 2) ∧
      (θ-t*c)*meanD ≤ h (l+2*θ)-h (l+θ)+c*Real.logb 2 p := by sorry
