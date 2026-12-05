-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_le_frankLiebFixedWeightObjective_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:51:44.322397+00:00
-- url     : https://prove2.me/submissions/5539c9e7-3583-4b13-9372-1a233009effc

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
import Theorems.hex_01.hex_c2.Thm_QIT_State_frankLiebSourceSigmaTerm_eq_frankLieb_sigmaTerm
import Theorems.hex_45.hex_9e.Thm_QIT_State_sandwichedRenyiQ_le_frankLiebSourceFixedWeightObjective_posDef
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

theorem solution
    [Nonempty a] {ρ σ H : CMatrix a}
    (hρ : ρ.PosDef) (hσ : σ.PosDef) (hH : H.PosDef)
    {α : ℝ} (hα_half : 1 / 2 < α) (hα_lt_one : α < 1) :
    sandwichedRenyiQ ρ σ hρ.posSemidef hσ.posSemidef α ≤
      frankLiebFixedWeightObjective ρ σ H α ((1 - α) / α) := by
  let c : ℝ := (1 - α) / α
  have hsource :
      sandwichedRenyiQ ρ σ hρ.posSemidef hσ.posSemidef α ≤
        frankLiebSourceFixedWeightObjective ρ σ H α c := by
    simpa [c] using
      sandwichedRenyiQ_le_frankLiebSourceFixedWeightObjective_posDef
        (a := a) (ρ := ρ) (σ := σ) (H := H)
        hρ hσ hH hα_half hα_lt_one
  have hsigma :
      frankLiebSourceSigmaTerm σ H c =
        (let K : CMatrix a := CFC.rpow H (-(1 / 2 : ℝ))
        ((CFC.rpow (K * CFC.rpow σ c * K) (1 / c)).trace).re) := by
    simpa [c] using frankLiebSourceSigmaTerm_eq_frankLieb_sigmaTerm
      (a := a) (σ := σ) (H := H) hσ hH (c := c)
  have hobj :
      frankLiebSourceFixedWeightObjective ρ σ H α c =
        frankLiebFixedWeightObjective ρ σ H α c := by
    unfold frankLiebSourceFixedWeightObjective frankLiebFixedWeightObjective
    rw [hsigma]
  exact hsource.trans_eq hobj
