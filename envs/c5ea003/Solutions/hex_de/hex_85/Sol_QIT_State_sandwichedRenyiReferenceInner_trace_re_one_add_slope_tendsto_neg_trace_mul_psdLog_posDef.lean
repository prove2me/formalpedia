-- Prove2me | solution 1 for QIT.State.sandwichedRenyiReferenceInner_trace_re_one_add_slope_tendsto_neg_trace_mul_psdLog_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:35:31.404025+00:00
-- url     : https://prove2.me/submissions/a771f027-cb04-484f-b35b-31ad9ae72915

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
import Theorems.hex_cc.hex_f5.Thm_QIT_State_sandwichedRenyiReferenceInner_trace_re_eq_trace_mul_reference_rpow_posDef
import Theorems.hex_77.hex_87.Thm_QIT_State_trace_mul_cfc_rpow_sub_one_inv_div_tendsto_neg_trace_mul_psdLog_posDef
import Theorems.hex_8a.hex_81.Thm_QIT_cMatrix_rpow_nonsing_inv_eq_rpow_neg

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
        ((sandwichedRenyiReferenceInner rho sigma (1 + p)).trace.re - 1) / p)
      (nhdsWithin (0 : Real) (Set.Ioi 0))
      (nhds (-((rho.matrix * psdLog sigma hSigma).trace.re))) := by
  let l : Filter Real := nhdsWithin (0 : Real) (Set.Ioi 0)
  let q : Real -> Real := fun p => p / (1 + p)
  have hidWithin : Filter.Tendsto (fun p : Real => p) l l := tendsto_id
  have hid : Filter.Tendsto (fun p : Real => p) l (nhds 0) := by
    exact (tendsto_nhdsWithin_iff.mp hidWithin).1
  have hq_nhds : Filter.Tendsto q l (nhds 0) := by
    have hcont : ContinuousAt (fun p : Real => p / (1 + p)) 0 := by
      exact continuousAt_id.div (continuousAt_const.add continuousAt_id) (by norm_num)
    simpa [q] using hcont.tendsto.comp hid
  have hq_pos : ∀ᶠ p in l, q p ∈ Set.Ioi (0 : Real) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp0 : 0 < p := by simpa using hp
    dsimp [q]
    exact div_pos hp0 (by linarith)
  have hq_tendsto :
      Filter.Tendsto q l (nhdsWithin (0 : Real) (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq_nhds, hq_pos⟩
  have hbase :=
    (trace_mul_cfc_rpow_sub_one_inv_div_tendsto_neg_trace_mul_psdLog_posDef
      (rho := rho) (sigma := sigma) hSigma).comp hq_tendsto
  have hfactor : Filter.Tendsto (fun p : Real => q p / p) l (nhds 1) := by
    have hcont : ContinuousAt (fun p : Real => (1 : Real) / (1 + p)) 0 := by
      exact continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num)
    have hlim : Filter.Tendsto (fun p : Real => (1 : Real) / (1 + p)) l (nhds 1) := by
      simpa using hcont.tendsto.comp hid
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have hp0 : 0 < p := by simpa using hp
    have hpne : p ≠ 0 := ne_of_gt hp0
    have hone : 1 + p ≠ 0 := by linarith
    dsimp [q]
    field_simp [hpne, hone]
  have hprod := hbase.mul hfactor
  have htarget :
      Filter.Tendsto
        (fun p : Real =>
          (((rho.matrix *
            (CFC.rpow sigma⁻¹ (q p) - (1 : CMatrix a))).trace).re / q p) *
              (q p / p))
        l
        (nhds (-((rho.matrix * psdLog sigma hSigma).trace.re))) := by
    simpa using hprod
  refine htarget.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  have hp0 : 0 < p := by simpa using hp
  have hpne : p ≠ 0 := ne_of_gt hp
  have halpha_ne : 1 + p ≠ 0 := by linarith
  have hqpos : 0 < q p := by
    dsimp [q]
    exact div_pos hp0 (by linarith)
  have hqne : q p ≠ 0 := ne_of_gt hqpos
  have htrace :=
    sandwichedRenyiReferenceInner_trace_re_eq_trace_mul_reference_rpow_posDef
      (rho := rho) (sigma := sigma) hSigma (alpha := 1 + p) halpha_ne
  have hexp : (1 - (1 + p)) / (1 + p) = -q p := by
    dsimp [q]
    field_simp [halpha_ne]
    ring
  rw [hexp, ← cMatrix_rpow_nonsing_inv_eq_rpow_neg hSigma (q p)] at htrace
  have hdiff :
      (rho.matrix * CFC.rpow sigma⁻¹ (q p)).trace.re - 1 =
        (rho.matrix * (CFC.rpow sigma⁻¹ (q p) - (1 : CMatrix a))).trace.re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one]
    simp [rho.trace_eq_one]
  symm
  calc
    ((sandwichedRenyiReferenceInner rho sigma (1 + p)).trace.re - 1) / p =
        ((rho.matrix * CFC.rpow sigma⁻¹ (q p)).trace.re - 1) / p := by
          rw [htrace]
    _ = ((rho.matrix * (CFC.rpow sigma⁻¹ (q p) - (1 : CMatrix a))).trace.re) / p := by
          rw [hdiff]
    _ = (((rho.matrix *
            (CFC.rpow sigma⁻¹ (q p) - (1 : CMatrix a))).trace).re / q p) *
          (q p / p) := by
          field_simp [hpne, hqne]
