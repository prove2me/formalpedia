-- Prove2me | solution 1 for QIT.State.sandwichedRenyiRotatedKraus_tracePairingBound_of_psdTracePower_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:50:39.504607+00:00
-- url     : https://prove2.me/submissions/0fc82600-f806-4055-b948-1d548dd01d52

import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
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
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Data.Fintype.Basic
import Theorems.hex_9c.hex_43.Thm_QIT_State_sandwichedRenyiRotatedKraus_tracePairingBound_of_regularizedInputOutput
import Theorems.hex_45.hex_77.Thm_QIT_cMatrix_normalized_regularized_tendsto_of_psdTracePower_eq_one
import Theorems.hex_9b.hex_88.Thm_QIT_cMatrix_rpow_trace_re_tendsto_add_pos_smul_one
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/






/-!
# High-alpha sandwiched Renyi DPI support

Beigi/rotated-Kraus high-alpha route, endpoint support, and `one_lt` channel
DPI reductions.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

open QIT
open QIT.State

open RenyiDPI.Statement





















































































































section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness

theorem solution
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (hσ : σ.matrix.PosDef) (hσΦ : (Φ.applyState σ).matrix.PosDef)
    (α q : ℝ) (hα_gt_one : 1 < α) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosSemidef)
    {B : CMatrix b} (hB : B.PosSemidef)
    (hBq : psdTracePower B hB q = 1) :
    (((MatrixMap.ofKraus
        (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) A) *
        B).trace).re ≤
      psdSchattenPNorm A hA ⟨α, lt_trans zero_lt_one hα_gt_one⟩ := by
  let L : κ → Matrix b a ℂ :=
    sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α
  let TA : CMatrix b := MatrixMap.ofKraus L A
  have hα_pos : 0 < α := lt_trans zero_lt_one hα_gt_one
  have hδlimit : Filter.Tendsto
      (fun δ : ℝ =>
        let Bδ : CMatrix b := B + δ • (1 : CMatrix b)
        let scale : ℝ := ((CFC.rpow Bδ q).trace.re) ^ (-(1 / q))
        ((TA * (scale • Bδ : CMatrix b)).trace).re)
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds ((TA * B).trace.re)) := by
    have hBnorm :=
      cMatrix_normalized_regularized_tendsto_of_psdTracePower_eq_one
        hB hpq.symm.pos hBq
    have hcont : Continuous fun M : CMatrix b => ((TA * M).trace).re := by
      fun_prop
    exact hcont.tendsto B |>.comp hBnorm
  have hleft_le_regularizedInput
      {ε : ℝ} (hε : 0 < ε) :
      ((TA * B).trace).re ≤
        psdSchattenPNorm (A + ε • (1 : CMatrix a))
          (cMatrix_posSemidef_add_pos_smul_one_posDef hA hε).posSemidef
          ⟨α, hα_pos⟩ := by
    exact le_of_tendsto hδlimit (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hreg :=
        sandwichedRenyiRotatedKraus_tracePairingBound_of_regularizedInputOutput
          K σ Φ hK hσ hσΦ α q hpq hA hB hε hδ
      simpa [L, TA, psdTracePower] using hreg)
  have hRtrace :=
    cMatrix_rpow_trace_re_tendsto_add_pos_smul_one hA hα_pos
  have hR : Filter.Tendsto
      (fun ε : ℝ =>
        ((CFC.rpow (A + ε • (1 : CMatrix a)) α).trace.re) ^ (1 / α))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (nhds (psdSchattenPNorm A hA ⟨α, hα_pos⟩)) := by
    have hcont : ContinuousAt
        (fun x : ℝ => x ^ (1 / α))
        ((CFC.rpow A α).trace.re) :=
      Real.continuousAt_rpow_const
        ((CFC.rpow A α).trace.re) (1 / α)
        (Or.inr (le_of_lt (one_div_pos.mpr hα_pos)))
    have h := hcont.tendsto.comp hRtrace
    simpa [psdSchattenPNorm, Internal.psdSchattenExpression, psdTracePower] using h
  exact ge_of_tendsto hR (by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h := hleft_le_regularizedInput hε
    simpa [psdSchattenPNorm, Internal.psdSchattenExpression, psdTracePower] using h)
