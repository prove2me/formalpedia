-- Prove2me | solution 1 for QIT.State.trace_mul_cfc_rpow_sub_one_inv_div_tendsto_neg_trace_mul_psdLog_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:33:56.363594+00:00
-- url     : https://prove2.me/submissions/6da1e3d8-9e36-4e81-aa60-1114bd24f0b8

import Definitions.hex_de.hex_da.Def_QIT_Information_Renyi_RenyiDPI_TraceLogBridge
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
import Theorems.hex_dd.hex_fe.Thm_QIT_State_psdLog_inv_eq_neg_psdLog_posDef

attribute [local instance] QIT.cMatrixCStarAlgebraForRelativeEntropyDPI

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







/-- Positive-definite matrix logarithms are the right endpoint of the
positive-power CFC difference quotient.

This is the fixed-reference CFC ingredient for the `alpha -> 1+` trace-log
endpoint: for a strictly positive matrix `sigma`,
`p^{-1}(sigma^p - I) -> log sigma` as `p -> 0+`. -/
theorem cMatrix_cfc_rpow_sub_one_tendsto_psdLog_posDef
    {sigma : CMatrix a} (hSigma : sigma.PosDef) :
    Filter.Tendsto
      (fun p : Real => cfc (fun x : Real => p⁻¹ * (x ^ p - 1)) sigma)
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds (psdLog sigma hSigma)) := by
  simpa [psdLog, CFC.log] using
    (CFC.tendsto_cfc_rpow_sub_one_log
      (a := sigma) (ha := Matrix.PosDef.isStrictlyPositive hSigma))

/-- Trace pairing form of
`cMatrix_cfc_rpow_sub_one_tendsto_psdLog_posDef`.

For fixed state `rho` and positive-definite reference `sigma`, the scalar
pairing against `rho` converges to the `Tr rho log sigma` contribution in the
trace-log endpoint. -/
theorem trace_mul_cfc_rpow_sub_one_tendsto_trace_mul_psdLog_posDef
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosDef) :
    Filter.Tendsto
      (fun p : Real =>
        ((rho.matrix * cfc (fun x : Real => p⁻¹ * (x ^ p - 1)) sigma).trace).re)
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds ((rho.matrix * psdLog sigma hSigma).trace.re)) := by
  have hmatrix := cMatrix_cfc_rpow_sub_one_tendsto_psdLog_posDef hSigma
  have hcont :
      Continuous fun X : CMatrix a => ((rho.matrix * X).trace).re := by
    have hmul : Continuous fun X : CMatrix a => rho.matrix * X := by
      fun_prop
    exact Complex.continuous_re.comp (Continuous.matrix_trace hmul)
  exact (hcont.tendsto (psdLog sigma hSigma)).comp hmatrix







/-- Trace pairing version of the positive-power quotient endpoint on the
inverse reference.

Equivalently, the right derivative of the inverse-reference power contributes
`- Tr rho log sigma`. -/
theorem trace_mul_cfc_rpow_sub_one_inv_tendsto_neg_trace_mul_psdLog_posDef
    (rho : State a) {sigma : CMatrix a} (hSigma : sigma.PosDef) :
    Filter.Tendsto
      (fun p : Real =>
        ((rho.matrix * cfc (fun x : Real => p⁻¹ * (x ^ p - 1)) sigma⁻¹).trace).re)
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds (-((rho.matrix * psdLog sigma hSigma).trace.re))) := by
  have h :=
    trace_mul_cfc_rpow_sub_one_tendsto_trace_mul_psdLog_posDef
      (rho := rho) (sigma := sigma⁻¹) hSigma.inv
  simpa [psdLog_inv_eq_neg_psdLog_posDef hSigma] using h























































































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
      (fun p : Real =>
        ((rho.matrix *
          (CFC.rpow sigma⁻¹ p - (1 : CMatrix a))).trace).re / p)
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds (-((rho.matrix * psdLog sigma hSigma).trace.re))) := by
  have h :=
    trace_mul_cfc_rpow_sub_one_inv_tendsto_neg_trace_mul_psdLog_posDef
      (rho := rho) (sigma := sigma) hSigma
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hpne : p ≠ 0 := ne_of_gt hp
  have hcfc :
      cfc (fun x : Real => p⁻¹ * (x ^ p - 1)) sigma⁻¹ =
        (p⁻¹ : Real) • (CFC.rpow sigma⁻¹ p - (1 : CMatrix a)) := by
    change cfc (fun x : Real => p⁻¹ • (x ^ p - 1)) sigma⁻¹ =
      (p⁻¹ : Real) • (CFC.rpow sigma⁻¹ p - (1 : CMatrix a))
    have hpowCont :
        ContinuousOn (fun x : Real => x ^ p) (spectrum Real sigma⁻¹) :=
      (Real.continuous_rpow_const (le_of_lt hp)).continuousOn
    have hsubCont :
        ContinuousOn (fun x : Real => x ^ p - 1) (spectrum Real sigma⁻¹) :=
      hpowCont.sub continuousOn_const
    rw [cfc_smul _ (hf := hsubCont),
      cfc_sub _ _ (hf := hpowCont),
      cfc_const_one Real (sigma⁻¹)
        (ha := Matrix.IsHermitian.isSelfAdjoint hSigma.inv.isHermitian)]
    have hrpowReal :
        CFC.rpow sigma⁻¹ p = cfc (fun x : Real => x ^ p) sigma⁻¹ := by
      simpa [CFC.rpow_eq_pow] using
        (CFC.rpow_eq_cfc_real (a := sigma⁻¹) (y := p)
          (ha := Matrix.nonneg_iff_posSemidef.mpr hSigma.inv.posSemidef))
    rw [← hrpowReal]
  calc
    ((rho.matrix *
        cfc (fun x : Real => p⁻¹ * (x ^ p - 1)) sigma⁻¹).trace).re =
        ((rho.matrix *
          ((p⁻¹ : Real) • (CFC.rpow sigma⁻¹ p - (1 : CMatrix a)))).trace).re := by
          rw [hcfc]
    _ = ((rho.matrix *
          (CFC.rpow sigma⁻¹ p - (1 : CMatrix a))).trace).re / p := by
          simp [Matrix.trace_smul, div_eq_mul_inv,
            mul_comm, mul_assoc]
          field_simp [hpne]
