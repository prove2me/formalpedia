-- Prove2me | solution 1 for QIT.State.sandwichedRenyiPSDReferenceHighAlphaFinite_tendsto_posDef_traceLog
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:36:51.595279+00:00
-- url     : https://prove2.me/submissions/a0431e5a-ee3b-4f05-b527-0333efc526f7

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
import Theorems.hex_15.hex_11.Thm_QIT_State_cfc_trace_rpow_one_add_sub_self_div_tendsto_of_tendsto_posSemidef
import Theorems.hex_ad.hex_ca.Thm_QIT_State_psdTracePower_one_add_sub_trace_div_eq_trace_cfc_rpow_sub_self_div
import Theorems.hex_04.hex_a0.Thm_QIT_State_relativeEntropyHighAlphaRightToOne_sub_tendsto_zero
import Theorems.hex_b4.hex_4c.Thm_QIT_State_sandwichedRenyiPSDReferenceHighAlphaFinite_tendsto_of_tracePower_slope_only
import Theorems.hex_90.hex_cc.Thm_QIT_State_sandwichedRenyiReferenceInner_one_add_tendsto_state_matrix_posDef
import Theorems.hex_9c.hex_73.Thm_QIT_State_sandwichedRenyiReferenceInner_tracePower_slope_tendsto_of_power_minus_trace_slope_posDef
import Theorems.hex_0d.hex_94.Thm_QIT_State_trace_cfc_mul_log_state_eq_neg_vonNeumann_mul_log2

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









































/-- CFC self endpoint for the sandwiched inner operator with positive-definite
reference. -/
theorem sandwichedRenyiReferenceInner_cfc_self_endpoint_posDef
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosDef) :
    Filter.Tendsto
      (fun p : Real =>
        ((cfc (fun x : Real => (x ^ (1 + p) - x) / p)
          (sandwichedRenyiReferenceInner rho sigma (1 + p))).trace).re)
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds (-rho.vonNeumann * Real.log 2)) := by
  have hEndpoint :=
    cfc_trace_rpow_one_add_sub_self_div_tendsto_of_tendsto_posSemidef
      (F := fun p : Real => sandwichedRenyiReferenceInner rho sigma (1 + p))
      rho
      (sandwichedRenyiReferenceInner_one_add_tendsto_state_matrix_posDef rho hSigma)
      (Filter.Eventually.of_forall fun p =>
        sandwichedRenyiReferenceInner_posSemidef rho hSigma.posSemidef (1 + p))
  simpa [trace_cfc_mul_log_state_eq_neg_vonNeumann_mul_log2 rho] using hEndpoint



/-- A CFC self-endpoint for the moving sandwiched inner operator implies the
raw self trace-power endpoint used by the high-`alpha` bridge. -/
theorem sandwichedRenyiReferenceInner_power_minus_trace_slope_tendsto_of_cfc_self_endpoint
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosSemidef)
    {L : Real}
    (hEndpoint :
      Filter.Tendsto
        (fun p : Real =>
          ((cfc (fun x : Real => (x ^ (1 + p) - x) / p)
            (sandwichedRenyiReferenceInner rho sigma (1 + p))).trace).re)
        (nhdsWithin (0 : Real) (Set.Ioi 0))
        (nhds L)) :
    Filter.Tendsto
      (fun p : Real =>
        (psdTracePower (sandwichedRenyiReferenceInner rho sigma (1 + p))
            (sandwichedRenyiReferenceInner_posSemidef rho hSigma (1 + p))
            (1 + p) -
          (sandwichedRenyiReferenceInner rho sigma (1 + p)).trace.re) / p)
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds L) := by
  refine hEndpoint.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact
    (psdTracePower_one_add_sub_trace_div_eq_trace_cfc_rpow_sub_self_div
      (sandwichedRenyiReferenceInner_posSemidef rho hSigma (1 + p)) hp).symm

/-- CFC self-endpoint form of the positive-definite reference raw
trace-power endpoint.

The reference trace derivative is supplied by
`sandwichedRenyiReferenceInner_trace_re_one_add_slope_tendsto_neg_trace_mul_psdLog_posDef`;
the only remaining input is the CFC endpoint for
`x ↦ (x^(1+p)-x)/p` along the moving inner operator. -/
theorem sandwichedRenyiReferenceInner_tracePower_slope_tendsto_of_cfc_self_endpoint_posDef
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosDef)
    (hEndpoint :
      Filter.Tendsto
        (fun p : Real =>
          ((cfc (fun x : Real => (x ^ (1 + p) - x) / p)
            (sandwichedRenyiReferenceInner rho sigma (1 + p))).trace).re)
        (nhdsWithin (0 : Real) (Set.Ioi 0))
        (nhds (-rho.vonNeumann * Real.log 2))) :
    Filter.Tendsto
      (fun p : Real =>
        (psdTracePower (sandwichedRenyiReferenceInner rho sigma (1 + p))
            (sandwichedRenyiReferenceInner_posSemidef
              rho hSigma.posSemidef (1 + p))
            (1 + p) - 1) / p)
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds
        (-rho.vonNeumann * Real.log 2 -
          (rho.matrix * psdLog sigma hSigma).trace.re)) := by
  exact
    sandwichedRenyiReferenceInner_tracePower_slope_tendsto_of_power_minus_trace_slope_posDef
      rho hSigma
      (sandwichedRenyiReferenceInner_power_minus_trace_slope_tendsto_of_cfc_self_endpoint
        rho hSigma.posSemidef hEndpoint)

/-- Positive-definite reference raw trace-power endpoint at `alpha = 1+`.

This closes the endpoint input previously supplied as a hypothesis: the moving
CFC self term is handled by the zero-inclusive uniform scalar endpoint above. -/
theorem sandwichedRenyiReferenceInner_tracePower_slope_tendsto_posDef
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosDef) :
    Filter.Tendsto
      (fun p : Real =>
        (psdTracePower (sandwichedRenyiReferenceInner rho sigma (1 + p))
            (sandwichedRenyiReferenceInner_posSemidef
              rho hSigma.posSemidef (1 + p))
            (1 + p) - 1) / p)
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds
        (-rho.vonNeumann * Real.log 2 -
          (rho.matrix * psdLog sigma hSigma).trace.re)) := by
  exact
    sandwichedRenyiReferenceInner_tracePower_slope_tendsto_of_cfc_self_endpoint_posDef
      rho hSigma
      (sandwichedRenyiReferenceInner_cfc_self_endpoint_posDef rho hSigma)















/-- Along the high-`alpha` right-neighborhood filter, `alpha - 1` tends to zero
from the right. -/
theorem relativeEntropyHighAlphaRightToOne_sub_tendsto_zero_within :
    Filter.Tendsto
      (fun alpha : {alpha : Real // 1 < alpha} => alpha.1 - 1)
      relativeEntropyHighAlphaRightToOne
      (nhdsWithin (0 : Real) (Set.Ioi 0)) := by
  rw [tendsto_nhdsWithin_iff]
  exact
    ⟨relativeEntropyHighAlphaRightToOne_sub_tendsto_zero,
      Filter.Eventually.of_forall fun alpha => sub_pos.mpr alpha.2⟩

/-- Positive-definite reference raw trace-power endpoint along the high-`alpha`
subtype filter. -/
theorem sandwichedRenyiReferenceInner_tracePower_slope_tendsto_posDef_highAlpha
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosDef) :
    Filter.Tendsto
      (fun alpha : {alpha : Real // 1 < alpha} =>
        (psdTracePower (sandwichedRenyiReferenceInner rho sigma alpha.1)
            (sandwichedRenyiReferenceInner_posSemidef
              rho hSigma.posSemidef alpha.1)
            alpha.1 - 1) / (alpha.1 - 1))
      relativeEntropyHighAlphaRightToOne
      (nhds
        (-rho.vonNeumann * Real.log 2 -
          (rho.matrix * psdLog sigma hSigma).trace.re)) := by
  have hp := sandwichedRenyiReferenceInner_tracePower_slope_tendsto_posDef rho hSigma
  have hsub := relativeEntropyHighAlphaRightToOne_sub_tendsto_zero_within
  have hcomp := hp.comp hsub
  refine hcomp.congr' ?_
  filter_upwards with alpha
  have hadd : (1 : Real) + (alpha.1 - 1) = alpha.1 := by ring
  simp [hadd, psdTracePower]





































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
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosDef) :
    Filter.Tendsto
      (fun alpha : {alpha : Real // 1 < alpha} =>
        sandwichedRenyiPSDReferenceHighAlphaFinite
          rho sigma hSigma.posSemidef alpha.1)
      relativeEntropyHighAlphaRightToOne
      (nhds
        (-rho.vonNeumann -
          ((rho.matrix * psdLog sigma hSigma).trace.re / Real.log 2))) := by
  refine
    sandwichedRenyiPSDReferenceHighAlphaFinite_tendsto_of_tracePower_slope_only
      rho hSigma.posSemidef
      (-rho.vonNeumann -
        ((rho.matrix * psdLog sigma hSigma).trace.re / Real.log 2)) ?_
  have hSlope :=
    sandwichedRenyiReferenceInner_tracePower_slope_tendsto_posDef_highAlpha
      rho hSigma
  have hscale :
      (-rho.vonNeumann -
          ((rho.matrix * psdLog sigma hSigma).trace.re / Real.log 2)) *
          Real.log 2 =
        -rho.vonNeumann * Real.log 2 -
          (rho.matrix * psdLog sigma hSigma).trace.re := by
    field_simp [(Real.log_pos one_lt_two).ne']
  simpa [hscale] using hSlope
