-- Prove2me | Theorems.hex_56.hex_6a.Thm_QIT_State_sandwichedRenyiQ_jointConcave_lowAlpha_of_fixedWeight_sInf_eq
-- name    : QIT.State.sandwichedRenyiQ_jointConcave_lowAlpha_of_fixedWeight_sInf_eq
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-05T02:51:00.403547+00:00
-- url     : https://prove2.me/theorems/566a174e-626c-5ea3-a57f-3d7b8e06a514
-- title:
--   Handoff from the fixed-weight `sInf` variational formula to joint
-- statement:
--   Handoff from the fixed-weight `sInf` variational formula to joint
--   concavity of the sandwiched `Q` functional.
--
--   This theorem isolates the remaining noncommutative Frank--Lieb variational
--   gap: once each `sandwichedRenyiQ` value is identified with the infimum over
--   fixed positive-definite weights, the already proved fixed-weight objective
--   concavity gives joint concavity of `Q`.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Renyi/FrankLieb/Concavity.lean#L3586-L3687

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

theorem QIT.State.sandwichedRenyiQ_jointConcave_lowAlpha_of_fixedWeight_sInf_eq
    [Nonempty a] {ρ₁ ρ₂ σ₁ σ₂ : CMatrix a}
    (hρ₁ : ρ₁.PosSemidef) (hρ₂ : ρ₂.PosSemidef)
    (hσ₁ : σ₁.PosDef) (hσ₂ : σ₂.PosDef)
    {α t : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hQ₁ :
      sInf (sandwichedRenyiQFixedWeightValueSet ρ₁ σ₁ α) =
        sandwichedRenyiQ ρ₁ σ₁ hρ₁ hσ₁.posSemidef α)
    (hQ₂ :
      sInf (sandwichedRenyiQFixedWeightValueSet ρ₂ σ₂ α) =
        sandwichedRenyiQ ρ₂ σ₂ hρ₂ hσ₂.posSemidef α)
    (hQt :
      sInf (sandwichedRenyiQFixedWeightValueSet
          (cMatrixConvexCombination t ρ₁ ρ₂)
          (cMatrixConvexCombination t σ₁ σ₂) α) =
        sandwichedRenyiQ
          (cMatrixConvexCombination t ρ₁ ρ₂)
          (cMatrixConvexCombination t σ₁ σ₂)
          (sandwichedRenyiQ_rho_mix_posSemidef hρ₁ hρ₂ ht0 ht1)
          (sandwichedRenyiQ_sigma_mix_posSemidef hσ₁.posSemidef hσ₂.posSemidef
            ht0 ht1)
          α) :
    t * sandwichedRenyiQ ρ₁ σ₁ hρ₁ hσ₁.posSemidef α +
        (1 - t) * sandwichedRenyiQ ρ₂ σ₂ hρ₂ hσ₂.posSemidef α ≤
      sandwichedRenyiQ
        (cMatrixConvexCombination t ρ₁ ρ₂)
        (cMatrixConvexCombination t σ₁ σ₂)
        (sandwichedRenyiQ_rho_mix_posSemidef hρ₁ hρ₂ ht0 ht1)
        (sandwichedRenyiQ_sigma_mix_posSemidef hσ₁.posSemidef hσ₂.posSemidef
          ht0 ht1)
        α := by sorry
