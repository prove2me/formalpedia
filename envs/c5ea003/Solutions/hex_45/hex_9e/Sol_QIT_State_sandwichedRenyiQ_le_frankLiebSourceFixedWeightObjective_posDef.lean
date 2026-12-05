-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_le_frankLiebSourceFixedWeightObjective_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:51:01.397514+00:00
-- url     : https://prove2.me/submissions/d0bbe158-7d28-4b26-9062-2edc0fbaeb57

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
import Theorems.hex_59.hex_5d.Thm_QIT_State_frankLiebSourceWitness_rpow_eq
import Theorems.hex_6d.hex_08.Thm_QIT_State_sandwichedRenyiQInner_mul_sourceWeight_trace_re_eq
import Theorems.hex_bc.hex_30.Thm_QIT_State_sandwichedRenyiQ_reverseHolder_norm_le_trace
import Theorems.hex_13.hex_71.Thm_QIT_cMatrix_rpow_posDef_of_posDef
import Theorems.hex_6f.hex_c8.Thm_QIT_trace_mul_posDef_re_pos
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/














/-!
# Finite-dimensional Schatten `p`-norm kernels

This module introduces the PSD matrix power-trace expression, the associated
spectral Schatten `p`-norm expression, and the finite-dimensional PSD trace
Holder upper bounds used by the one-shot Renyi proof route.

The reverse-Holder and support-domination side of the route is handled by
separate negative-power infrastructure.
-/


open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]























namespace Matrix









/-- A positive-definite right-hand matrix supports every matrix: its kernel is
zero. -/
theorem Supports.of_right_posDef (M N : CMatrix a) (hN : N.PosDef) :
    Supports M N := by
  intro v hv
  have hvzero : N.mulVec v = N.mulVec 0 := by
    simpa using hv
  have hv0 : v = 0 :=
    (Matrix.mulVec_injective_of_isUnit hN.isUnit) hvzero
  simp [hv0]















variable {r : Type v} [Fintype r] [DecidableEq r]











end Matrix








































































namespace State

variable {b : Type v} [Fintype b] [DecidableEq b]





end State





















section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity








































































































namespace SchattenOrder



















end SchattenOrder











































































































































end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Frank--Lieb concavity support

Frank--Lieb concavity and low-alpha sandwiched Renyi `Q` concavity tools.
-/

section

open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



namespace State

open RenyiDPI.Statement

















/-- Definition bridge from matrix-level `sandwichedRenyiQ` to the PSD trace
power used by the Schatten variational API. -/
theorem sandwichedRenyiQ_eq_psdTracePower_QInner
    {ρ σ : CMatrix a} (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (α : ℝ) :
    sandwichedRenyiQ ρ σ hρ hσ α =
      psdTracePower (sandwichedRenyiQInner ρ σ α)
        (sandwichedRenyiQInner_posSemidef hρ hσ α) α := by
  unfold sandwichedRenyiQ sandwichedRenyiQInner psdTracePower
  rfl





































/-- The inner matrix in Gour's source-shaped sigma term is positive
definite for positive-definite `σ` and `H`. -/
theorem frankLiebSourceSigmaTerm_inner_posDef
    {σ H : CMatrix a} (hσ : σ.PosDef) (hH : H.PosDef) (c : ℝ) :
    let D : CMatrix a := CFC.rpow σ (-(c / 2))
    (D * H * D).PosDef := by
  let D : CMatrix a := CFC.rpow σ (-(c / 2))
  have hD : D.PosDef := by
    simpa [D] using cMatrix_rpow_posDef_of_posDef hσ (-(c / 2))
  have hDstar : star D = D := hD.isHermitian.eq
  have hconj : (D * H * star D).PosDef := by
    rw [Matrix.IsUnit.posDef_star_right_conjugate_iff hD.isUnit]
    exact hH
  rwa [hDstar] at hconj

/-- Gour's source-shaped sigma term is positive on positive-definite inputs. -/
theorem frankLiebSourceSigmaTerm_pos
    [Nonempty a] {σ H : CMatrix a} (hσ : σ.PosDef) (hH : H.PosDef) (c : ℝ) :
    0 < frankLiebSourceSigmaTerm σ H c := by
  let D : CMatrix a := CFC.rpow σ (-(c / 2))
  have hinner : (D * H * D).PosDef := by
    simpa [D] using frankLiebSourceSigmaTerm_inner_posDef
      (a := a) (σ := σ) (H := H) hσ hH c
  have hpow : (CFC.rpow (D * H * D) (-(1 / c))).PosDef :=
    cMatrix_rpow_posDef_of_posDef hinner (-(1 / c))
  exact (Complex.pos_iff.mp (Matrix.PosDef.trace_pos hpow)).1



omit [Fintype a] [DecidableEq a] in
private theorem lowAlpha_rpow_bound_to_fixedWeight
    {Q x y α c : ℝ} (hQ : 0 ≤ Q) (hx : 0 ≤ x) (hy : 0 < y)
    (hα_pos : 0 < α) (hc : c = (1 - α) / α)
    (hbound : Q ^ (1 / α) ≤ x * y ^ c) :
    Q ≤ x ^ α * y ^ (1 - α) := by
  have hα_ne : α ≠ 0 := ne_of_gt hα_pos
  have hQ_pow : (Q ^ (1 / α)) ^ α = Q := by
    simpa [one_div] using Real.rpow_inv_rpow hQ hα_ne
  have hleft_nonneg : 0 ≤ Q ^ (1 / α) :=
    Real.rpow_nonneg hQ (1 / α)
  have hraise :
      (Q ^ (1 / α)) ^ α ≤ (x * y ^ c) ^ α :=
    Real.rpow_le_rpow hleft_nonneg hbound hα_pos.le
  have hyc_nonneg : 0 ≤ y ^ c := Real.rpow_nonneg hy.le c
  have hmul_pow :
      (x * y ^ c) ^ α = x ^ α * (y ^ c) ^ α := by
    rw [Real.mul_rpow hx hyc_nonneg]
  have hy_pow :
      (y ^ c) ^ α = y ^ (1 - α) := by
    calc
      (y ^ c) ^ α = y ^ (c * α) := by
        rw [← Real.rpow_mul hy.le c α]
      _ = y ^ (1 - α) := by
        rw [hc]
        field_simp [hα_ne]
  calc
    Q = (Q ^ (1 / α)) ^ α := hQ_pow.symm
    _ ≤ (x * y ^ c) ^ α := hraise
    _ = x ^ α * y ^ (1 - α) := by
      rw [hmul_pow, hy_pow]





























































































































































































































































end State

end

end QIT

end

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
      frankLiebSourceFixedWeightObjective ρ σ H α ((1 - α) / α) := by
  let c : ℝ := (1 - α) / α
  let D : CMatrix a := CFC.rpow σ (-(c / 2))
  let W : CMatrix a := D * H * D
  let y : ℝ := frankLiebSourceSigmaTerm σ H c
  let Y : CMatrix a := CFC.rpow W (-(1 / c))
  let N : CMatrix a := (y⁻¹ : ℝ) • Y
  let Q : ℝ := sandwichedRenyiQ ρ σ hρ.posSemidef hσ.posSemidef α
  let x : ℝ := ((ρ * H).trace).re
  let M : CMatrix a := sandwichedRenyiQInner ρ σ α
  have hα_pos : 0 < α := by linarith
  have hα_half_le : 1 / 2 ≤ α := le_of_lt hα_half
  have hQ_nonneg : 0 ≤ Q := by
    have hM : M.PosSemidef := by
      simpa [M] using sandwichedRenyiQInner_posSemidef hρ.posSemidef hσ.posSemidef α
    have hpow_nonneg : 0 ≤ psdTracePower M hM α :=
      psdTracePower_nonneg M hM α
    simpa [Q, M, sandwichedRenyiQ_eq_psdTracePower_QInner] using hpow_nonneg
  have hx_nonneg : 0 ≤ x := by
    exact le_of_lt (by
      simpa [x] using _root_.QIT.trace_mul_posDef_re_pos hρ hH)
  have hW : W.PosDef := by
    simpa [W, D] using frankLiebSourceSigmaTerm_inner_posDef
      (a := a) (σ := σ) (H := H) hσ hH c
  have hy_pos : 0 < y := by
    simpa [y] using frankLiebSourceSigmaTerm_pos
      (a := a) (σ := σ) (H := H) hσ hH c
  have hY : Y.PosDef := by
    simpa [Y] using cMatrix_rpow_posDef_of_posDef hW (-(1 / c))
  have hNdef : N.PosDef := by
    simpa [N] using Matrix.PosDef.smul hY (inv_pos.mpr hy_pos)
  have hN : N.PosSemidef := hNdef.posSemidef
  have hNtr : N.trace.re = 1 := by
    have hy_ne : y ≠ 0 := ne_of_gt hy_pos
    have hYtr : Y.trace.re = y := by
      simp [Y, y, frankLiebSourceSigmaTerm, W, D]
    calc
      N.trace.re = (((y⁻¹ : ℝ) • Y : CMatrix a).trace).re := by
        rfl
      _ = y⁻¹ * Y.trace.re := by
        simp [Matrix.trace_smul, Complex.mul_re]
      _ = y⁻¹ * y := by rw [hYtr]
      _ = 1 := inv_mul_cancel₀ hy_ne
  have hSupport : Matrix.Supports M N :=
    Matrix.Supports.of_right_posDef M N hNdef
  have hvar :
      Q ^ (1 / α) ≤ ((M * CFC.rpow N (1 - 1 / α)).trace).re := by
    simpa [Q, M] using
      sandwichedRenyiQ_reverseHolder_norm_le_trace
        (ρ := ρ) (σ := σ) (N := N)
        hρ.posSemidef hσ.posSemidef hN hNtr hα_half_le hα_lt_one hSupport
  have hNrpow :
      CFC.rpow N (1 - 1 / α) = (y ^ c : ℝ) • W := by
    simpa [N, Y, W, D, y, c] using
      frankLiebSourceWitness_rpow_eq
        (a := a) (σ := σ) (H := H) hσ hH hα_half hα_lt_one (rfl : c = (1 - α) / α)
  have htraceW : ((M * W).trace).re = x := by
    simpa [M, W, D, x, c] using
      sandwichedRenyiQInner_mul_sourceWeight_trace_re_eq
        (a := a) (ρ := ρ) (σ := σ) (H := H) hσ
        (α := α) (c := c) (rfl : c = (1 - α) / α)
  have htrace :
      ((M * CFC.rpow N (1 - 1 / α)).trace).re = x * y ^ c := by
    rw [hNrpow]
    calc
      ((M * ((y ^ c : ℝ) • W : CMatrix a)).trace).re =
          y ^ c * ((M * W).trace).re := by
            simp [Matrix.trace_smul, Complex.mul_re]
      _ = x * y ^ c := by
            rw [htraceW]
            ring
  have hbound : Q ^ (1 / α) ≤ x * y ^ c := by
    rw [htrace] at hvar
    exact hvar
  have hscalar :
      Q ≤ x ^ α * y ^ (1 - α) :=
    lowAlpha_rpow_bound_to_fixedWeight
      (Q := Q) (x := x) (y := y) (α := α) (c := c)
      hQ_nonneg hx_nonneg hy_pos hα_pos (rfl : c = (1 - α) / α) hbound
  simpa [frankLiebSourceFixedWeightObjective, Q, x, y, c] using hscalar
