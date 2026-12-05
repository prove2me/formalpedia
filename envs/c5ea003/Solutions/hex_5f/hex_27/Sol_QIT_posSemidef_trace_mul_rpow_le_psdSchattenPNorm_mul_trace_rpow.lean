-- Prove2me | solution 1 for QIT.posSemidef_trace_mul_rpow_le_psdSchattenPNorm_mul_trace_rpow
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:48:09.369028+00:00
-- url     : https://prove2.me/submissions/28906c55-176d-40c6-858f-79e7da631fa3

import Definitions.hex_51.hex_83.Def_QIT_Information_Renyi_FrankLieb_Variational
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
import Theorems.hex_22.hex_48.Thm_QIT_cMatrix_rpow_real_smul_posSemidef_schatten
import Theorems.hex_fa.hex_75.Thm_QIT_psd_trace_rpow_holder_variational_upper

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Frank--Lieb variational representation

Epstein/Frank--Lieb variational objectives and value-set machinery for the
low-alpha sandwiched Renyi route.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

open QIT

universe u v w



variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

theorem solution
    {M X : CMatrix a} (hM : M.PosSemidef) (hX : X.PosSemidef)
    {c : ℝ} (hc_pos : 0 < c) (hc_lt_one : c < 1) :
    ((M * CFC.rpow X (1 - c)).trace).re ≤
      psdSchattenPNorm M hM ⟨1 / c, one_div_pos.mpr hc_pos⟩ *
        X.trace.re ^ (1 - c) := by
  let S : ℝ := X.trace.re
  let T : ℝ := ((M * CFC.rpow X (1 - c)).trace).re
  have hS_nonneg : 0 ≤ S := by
    simpa [S] using (Matrix.PosSemidef.trace_nonneg hX).1
  have hr_pos : 0 < 1 - c := sub_pos.mpr hc_lt_one
  by_cases hS_zero : S = 0
  · have hX_trace_im : X.trace.im = 0 :=
      (Matrix.PosSemidef.trace_nonneg hX).2.symm
    have hX_trace_zero : X.trace = 0 := by
      exact Complex.ext (by simpa [S] using hS_zero) hX_trace_im
    have hX_zero : X = 0 := (Matrix.PosSemidef.trace_eq_zero_iff hX).mp hX_trace_zero
    have hXpow_zero : CFC.rpow X (1 - c) = 0 := by
      rw [hX_zero]
      simpa using (CFC.zero_rpow (A := CMatrix a) (x := 1 - c) (ne_of_gt hr_pos))
    rw [hXpow_zero]
    simp [S, hS_zero, Real.zero_rpow (ne_of_gt hr_pos)]
  · have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hS_zero)
    let N : CMatrix a := (S⁻¹ : ℝ) • X
    have hscale_nonneg : 0 ≤ S⁻¹ := inv_nonneg.mpr hS_nonneg
    have hN : N.PosSemidef := by
      simpa [N] using Matrix.PosSemidef.smul hX hscale_nonneg
    have hNtr : N.trace.re = 1 := by
      have hX_trace_im : X.trace.im = 0 :=
        (Matrix.PosSemidef.trace_nonneg hX).2.symm
      simp [N, S, Matrix.trace_smul, Complex.mul_re, hX_trace_im,
        inv_mul_cancel₀ hS_zero]
    have hpq : (1 / c).HolderConjugate (1 / (1 - c)) := by
      simpa [one_div] using Real.HolderConjugate.inv_one_sub_inv hc_pos hc_lt_one
    have hr : 1 - c = 1 / (1 / (1 - c)) := by
      field_simp [ne_of_gt hr_pos]
    have hholder :
        ((M * CFC.rpow N (1 - c)).trace).re ≤
          psdSchattenPNorm M hM ⟨1 / c, one_div_pos.mpr hc_pos⟩ :=
      psd_trace_rpow_holder_variational_upper
        (M := M) (N := N) hM hN hNtr hpq hr
    have hNpow :
        CFC.rpow N (1 - c) =
          (S⁻¹ ^ (1 - c) : ℝ) • CFC.rpow X (1 - c) := by
      simpa [N] using
        cMatrix_rpow_real_smul_posSemidef_schatten
          (A := X) (s := 1 - c) hX hscale_nonneg
    have hholder' :
        ((M * ((S⁻¹ ^ (1 - c) : ℝ) • CFC.rpow X (1 - c))).trace).re ≤
          psdSchattenPNorm M hM ⟨1 / c, one_div_pos.mpr hc_pos⟩ := by
      have hholder' := hholder
      rw [hNpow] at hholder'
      exact hholder'
    have htrace_smul :
        ((M * ((S⁻¹ ^ (1 - c) : ℝ) • CFC.rpow X (1 - c))).trace).re =
          S⁻¹ ^ (1 - c) * T := by
      simp [T, Matrix.trace_smul, Complex.mul_re]
    have hscaled :
        S⁻¹ ^ (1 - c) * T ≤
          psdSchattenPNorm M hM ⟨1 / c, one_div_pos.mpr hc_pos⟩ := by
      simpa [htrace_smul] using hholder'
    have hSr_nonneg : 0 ≤ S ^ (1 - c) := Real.rpow_nonneg hS_nonneg _
    have hSr_pos : 0 < S ^ (1 - c) := Real.rpow_pos_of_pos hS_pos _
    have hscale_mul : S⁻¹ ^ (1 - c) * S ^ (1 - c) = 1 := by
      rw [Real.inv_rpow hS_nonneg]
      exact inv_mul_cancel₀ (ne_of_gt hSr_pos)
    have hmul :
        (S⁻¹ ^ (1 - c) * T) * S ^ (1 - c) ≤
          psdSchattenPNorm M hM ⟨1 / c, one_div_pos.mpr hc_pos⟩ * S ^ (1 - c) :=
      mul_le_mul_of_nonneg_right hscaled hSr_nonneg
    calc
      T = (S⁻¹ ^ (1 - c) * T) * S ^ (1 - c) := by
            exact
              (calc
                (S⁻¹ ^ (1 - c) * T) * S ^ (1 - c) =
                    T * (S⁻¹ ^ (1 - c) * S ^ (1 - c)) := by ring
                _ = T := by rw [hscale_mul, mul_one]).symm
      _ ≤ psdSchattenPNorm M hM ⟨1 / c, one_div_pos.mpr hc_pos⟩ *
          S ^ (1 - c) := hmul
