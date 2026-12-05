-- Prove2me | Theorems.hex_b1.hex_fc.Thm_QIT_State_sandwichedRenyiQ_marginalA_ge_of_localRightUnitary_twirling
-- name    : QIT.State.sandwichedRenyiQ_marginalA_ge_of_localRightUnitary_twirling
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:55:09.253524+00:00
-- url     : https://prove2.me/theorems/b1fc4a8a-037a-5726-907b-fc96ee03ede5
-- title:
--   If a finite local-right-unitary ensemble realizes the partial-trace
-- statement:
--   If a finite local-right-unitary ensemble realizes the partial-trace
--   depolarizing twirl, then Frank--Lieb joint concavity gives the low-`α`
--   partial-trace monotonicity for the PSD-friendly `Q` functional.
--
--   This theorem isolates the remaining finite-design input in the Gour/Frank--Lieb
--   route.  The hypotheses `hTwirlρ` and `hTwirlσ` are exactly the local twirling
--   identity
--   `Twirl_B(X) = Tr_B(X) ⊗ π_B`; no DPI or partial-trace monotonicity is assumed.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/FrankLieb/Concavity.lean#L4217-L4325

import Definitions.hex_76.hex_8b.Def_QIT_Information_Renyi_FrankLieb_Concavity
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Convex.Cone.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic

namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



open QIT
open QIT.State

open RenyiDPI.Statement

theorem QIT.State.sandwichedRenyiQ_marginalA_ge_of_localRightUnitary_twirling
    {b : Type v} [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b]
    {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (U : ι → Matrix.unitaryGroup b ℂ)
    {ρ σ : CMatrix (Prod a b)}
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (hw_nonneg : ∀ i ∈ s, 0 ≤ w i)
    (hw_sum : ∑ i ∈ s, w i = 1)
    (hTwirlρ :
      (∑ i ∈ s, (w i : ℂ) •
        ((localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * ρ *
          star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)))) =
        Matrix.kronecker (partialTraceB ρ) (maximallyMixed b).matrix)
    (hTwirlσ :
      (∑ i ∈ s, (w i : ℂ) •
        ((localRightUnitary (a := a) (U i) : CMatrix (Prod a b)) * σ *
          star (localRightUnitary (a := a) (U i) : CMatrix (Prod a b)))) =
        Matrix.kronecker (partialTraceB σ) (maximallyMixed b).matrix) :
    sandwichedRenyiQ ρ σ hρ hσ α ≤
      sandwichedRenyiQ
        (partialTraceB ρ) (partialTraceB σ)
        (partialTraceB_posSemidef hρ)
        (partialTraceB_posSemidef hσ)
        α := by sorry
