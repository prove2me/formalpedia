-- Prove2me | Theorems.hex_6c.hex_d8.Thm_Nonadditivity_SMFiniteCompletion_retained_entropy
-- name    : Nonadditivity.SMFiniteCompletion.retained_entropy
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:24:26.509843+00:00
-- url     : https://prove2.me/theorems/6cd88f2f-ba48-5714-8ed9-d7734b4a89c6
-- title:
--   The retained entropy in (S14), expressed by the exact core identity
-- statement:
--   The retained entropy in (S14), expressed by the exact core identity
--   2 S(β) = |C| log p − 2 f(C). All displayed rates are in bits per site.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/SMFiniteCompletion.lean#L11-L55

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

theorem Nonadditivity.SMFiniteCompletion.retained_entropy {p N : ℕ} [NeZero p] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : System p N d) (ρ : DensityMatrix d)
    (C : (Fin N → Bool) → Finset (Fin N)) (inc : ∀ b, sites b ⊆ C b)
    {l k u c ε : ℝ} (hN : 0 < N) (hl : l ∈ Set.Icc 0 1) (hk : 0 < k)
    (overhead : 0 ≤ ε) (cost : mean (added C) l ≤ N*c) :
    let f := deficit P ρ
    let δ := l*Real.logb 2 ((p:ℝ)/k) - Real.logb 2 (1+((p:ℝ)-1)*u^2)/2
      + ε - mean f l / (N*Real.log 2)
    TrialBounds.memory C f (Real.log p) l / Real.log 2 ≤
      l*Real.logb 2 (k^2/(p:ℝ)) + Real.logb 2 (1+((p:ℝ)-1)*u^2)
        + c*Real.logb 2 p + 2*δ := by sorry
