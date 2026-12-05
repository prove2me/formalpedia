-- Prove2me | solution 1 for QIT.State.sandwichedRenyiPSDReferenceHighAlphaFinite_tendsto_of_tracePower_slope_only
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:32:13.07996+00:00
-- url     : https://prove2.me/submissions/cb2bbed0-0da0-4d59-b654-13aeec8275d6

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.DSlope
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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
import Theorems.hex_a9.hex_bc.Thm_QIT_State_real_log_slope_tendsto_of_value_slope_tendsto
import Theorems.hex_1d.hex_94.Thm_QIT_State_real_value_tendsto_one_of_sub_div_tendsto
import Theorems.hex_04.hex_a0.Thm_QIT_State_relativeEntropyHighAlphaRightToOne_sub_tendsto_zero

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/













/-!
# Sandwiched Renyi alpha-to-one trace-log bridge

High-alpha curve, source-limit PSD-reference relative entropy, and trace-log
endpoint bridge declarations for sandwiched Renyi.
-/


open Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator UniformConvergence

namespace QIT

universe u v

noncomputable section



namespace State

variable {a : Type u} [Fintype a] [DecidableEq a]























































/-- Base-2 version of `real_log_slope_tendsto_of_value_slope_tendsto`. -/
theorem real_log2_slope_tendsto_of_value_slope_tendsto
    {β : Type*} {l : Filter β} {T denom : β -> Real} {L : Real}
    (hT : Filter.Tendsto T l (nhds 1))
    (hslope : Filter.Tendsto (fun b => (T b - 1) / denom b) l (nhds L))
    (hdenom : ∀ᶠ b in l, denom b ≠ 0) :
    Filter.Tendsto (fun b => log2 (T b) / denom b) l
      (nhds (L / Real.log 2)) := by
  have hlog :=
    real_log_slope_tendsto_of_value_slope_tendsto hT hslope hdenom
  have hdiv := hlog.div_const (Real.log 2)
  refine hdiv.congr' ?_
  filter_upwards with b
  ring_nf
  simp [log2, div_eq_mul_inv, mul_comm, mul_assoc]

















































end State

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/













/-!
# Sandwiched Renyi alpha-to-one trace-log bridge

High-alpha curve, source-limit PSD-reference relative entropy, and trace-log
endpoint bridge declarations for sandwiched Renyi.
-/



open Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator UniformConvergence

open QIT

universe u v





open QIT
open QIT.State

variable {a : Type u} [Fintype a] [DecidableEq a]

theorem solution
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    (D : Real)
    (hTracePowerSlope :
      Filter.Tendsto
        (fun alpha : {alpha : Real // 1 < alpha} =>
          (psdTracePower (sandwichedRenyiReferenceInner rho sigma alpha.1)
              (sandwichedRenyiReferenceInner_posSemidef rho hSigma alpha.1)
              alpha.1 - 1) / (alpha.1 - 1))
        relativeEntropyHighAlphaRightToOne
        (nhds (D * Real.log 2))) :
    Filter.Tendsto
      (fun alpha : {alpha : Real // 1 < alpha} =>
        sandwichedRenyiPSDReferenceHighAlphaFinite rho sigma hSigma alpha.1)
      relativeEntropyHighAlphaRightToOne
      (nhds D) := by
  let T : {alpha : Real // 1 < alpha} -> Real := fun alpha =>
    psdTracePower (sandwichedRenyiReferenceInner rho sigma alpha.1)
      (sandwichedRenyiReferenceInner_posSemidef rho hSigma alpha.1)
      alpha.1
  let denom : {alpha : Real // 1 < alpha} -> Real := fun alpha => alpha.1 - 1
  change
    Filter.Tendsto (fun alpha : {alpha : Real // 1 < alpha} =>
      (T alpha - 1) / denom alpha) relativeEntropyHighAlphaRightToOne
      (nhds (D * Real.log 2)) at hTracePowerSlope
  have hdenom0 : Filter.Tendsto denom relativeEntropyHighAlphaRightToOne (nhds 0) := by
    simpa [denom] using relativeEntropyHighAlphaRightToOne_sub_tendsto_zero
  have hdenom : ∀ᶠ alpha in relativeEntropyHighAlphaRightToOne, denom alpha ≠ 0 :=
    Filter.Eventually.of_forall fun alpha => by
      dsimp [denom]
      exact ne_of_gt (sub_pos.mpr alpha.2)
  have hTracePower : Filter.Tendsto T relativeEntropyHighAlphaRightToOne (nhds 1) :=
    real_value_tendsto_one_of_sub_div_tendsto hdenom0 hTracePowerSlope hdenom
  have hlog2 :=
    real_log2_slope_tendsto_of_value_slope_tendsto
      (T := T) (denom := denom) hTracePower hTracePowerSlope hdenom
  have hscale : (D * Real.log 2) / Real.log 2 = D := by
    field_simp [(Real.log_pos one_lt_two).ne']
  have hscale' : Real.log 2 * ((Real.log 2)⁻¹ * D) = D := by
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt (Real.log_pos one_lt_two)), one_mul]
  have hscale'' : D * (Real.log 2 * (Real.log 2)⁻¹) = D := by
    rw [mul_inv_cancel₀ (ne_of_gt (Real.log_pos one_lt_two)), mul_one]
  simpa [T, denom, sandwichedRenyiPSDReferenceHighAlphaFinite, one_div,
    div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hscale, hscale', hscale''] using hlog2
