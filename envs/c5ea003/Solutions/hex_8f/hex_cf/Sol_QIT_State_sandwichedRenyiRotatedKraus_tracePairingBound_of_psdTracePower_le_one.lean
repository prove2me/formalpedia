-- Prove2me | solution 1 for QIT.State.sandwichedRenyiRotatedKraus_tracePairingBound_of_psdTracePower_le_one
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:51:22.601431+00:00
-- url     : https://prove2.me/submissions/26451442-1b7c-4da3-bb45-c91d65a01699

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
import Theorems.hex_44.hex_69.Thm_QIT_State_sandwichedRenyiRotatedKraus_tracePairingBound_of_psdTracePower_eq_one
import Theorems.hex_b8.hex_bf.Thm_QIT_psdTracePower_normalized_real_smul_eq_one_of_ne_zero
import Theorems.hex_d4.hex_85.Thm_QIT_psdTracePower_pos_of_ne_zero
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









/-- PSD Schatten `p`-norm expressions are nonnegative. -/
theorem psdSchattenPNorm_nonneg
    (A : CMatrix a) (hA : A.PosSemidef) (p : SchattenOrder) :
    0 ≤ psdSchattenPNorm A hA p :=
  Real.rpow_nonneg (psdTracePower_nonneg A hA p) _

































































































































end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Hermitian PSD trace-pairing duality

This module provides the real Hilbert-space layer on Hermitian complex matrices
used by the SDP/conic-duality route.  The public API represents continuous real
linear functionals on Hermitian matrices by trace pairing against a Hermitian
matrix, and upgrades positive functionals on the PSD cone to PSD
representatives.

The ambient bridge starts from an arbitrary continuous real functional on the
ambient `CMatrix n` space, restricts it to Hermitian matrices, and extracts a
positive-semidefinite Hermitian trace-pairing representative.
-/

section

open scoped ComplexOrder MatrixOrder
open Matrix Complex

namespace QIT

universe u

noncomputable section

variable {n : Type u} [Fintype n] [DecidableEq n]

/-! ## Matrix-level PSD trace-pairing support -/







/-- Positive trace functionals preserve Loewner inequalities. -/
public theorem cMatrix_trace_mul_le_of_le_posSemidef_left
    {A B W : CMatrix n} (hW : W.PosSemidef) (hAB : A ≤ B) :
    ((W * A).trace).re ≤ ((W * B).trace).re := by
  have hdiff : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hnonneg : 0 ≤ ((W * (B - A)).trace).re :=
    cMatrix_trace_mul_posSemidef_re_nonneg hW hdiff
  have htrace :
      ((W * (B - A)).trace).re =
        ((W * B).trace).re - ((W * A).trace).re := by
    simp [Matrix.mul_sub, Matrix.trace_sub]
  rw [htrace] at hnonneg
  linarith





/-! ## Hermitian matrices as a real Hilbert space -/



namespace HermitianMatrix































































end HermitianMatrix





namespace HermitianMatrix





end HermitianMatrix

export HermitianMatrix (inner_eq_tracePairing norm_sq_eq_tracePairing_self)





























end

end QIT

end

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
    (hBq : psdTracePower B hB q ≤ 1) :
    (((MatrixMap.ofKraus
        (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) A) *
        B).trace).re ≤
      psdSchattenPNorm A hA ⟨α, lt_trans zero_lt_one hα_gt_one⟩ := by
  classical
  let L : κ → Matrix b a ℂ :=
    sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α
  let TA : CMatrix b := MatrixMap.ofKraus L A
  by_cases hBzero : B = 0
  · have htrace_zero : ((TA * B).trace).re = 0 := by
      simp [hBzero]
    rw [htrace_zero]
    exact psdSchattenPNorm_nonneg A hA ⟨α, lt_trans zero_lt_one hα_gt_one⟩
  · let scale : ℝ := (psdTracePower B hB q) ^ (-(1 / q))
    let Bn : CMatrix b := scale • B
    have hq_pos : 0 < q := hpq.symm.pos
    have hSpos : 0 < psdTracePower B hB q :=
      psdTracePower_pos_of_ne_zero B hB hBzero
    have hscale_nonneg : 0 ≤ scale := by
      exact Real.rpow_nonneg (le_of_lt hSpos) (-(1 / q))
    have hBn : Bn.PosSemidef := by
      simpa [Bn] using Matrix.PosSemidef.smul hB hscale_nonneg
    have hBnq : psdTracePower Bn hBn q = 1 := by
      simpa [scale, Bn] using
        psdTracePower_normalized_real_smul_eq_one_of_ne_zero hB hBzero hq_pos
    have hbound_Bn :
        ((TA * Bn).trace).re ≤
          psdSchattenPNorm A hA ⟨α, lt_trans zero_lt_one hα_gt_one⟩ := by
      simpa [L, TA, Bn] using
        sandwichedRenyiRotatedKraus_tracePairingBound_of_psdTracePower_eq_one
          K σ Φ hK hσ hσΦ α q hα_gt_one hpq hA hBn hBnq
    have hscale_ge_one : 1 ≤ scale := by
      have hSle : psdTracePower B hB q ≤ 1 := hBq
      have hnonpos : -(1 / q) ≤ 0 := by
        exact neg_nonpos.mpr (one_div_nonneg.mpr (le_of_lt hq_pos))
      simpa [scale] using
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hSpos hSle hnonpos
    have hB_le_Bn : B ≤ Bn := by
      rw [Matrix.le_iff]
      have hdiff : (Bn - B).PosSemidef := by
        have hcoeff : 0 ≤ scale - 1 := sub_nonneg.mpr hscale_ge_one
        have hscaled : ((scale - 1) • B : CMatrix b).PosSemidef :=
          Matrix.PosSemidef.smul hB hcoeff
        have hdiff_eq : Bn - B = (scale - 1) • B := by
          calc
            Bn - B = scale • B - (1 : ℝ) • B := by
              simp [Bn]
            _ = (scale - 1) • B := by
              rw [← sub_smul]
        simpa [hdiff_eq] using hscaled
      simpa [sub_eq_add_neg] using hdiff
    have hTA : TA.PosSemidef := by
      simpa [TA] using MatrixMap.ofKraus_mapsPositive L A hA
    have htrace_le :
        ((TA * B).trace).re ≤ ((TA * Bn).trace).re :=
      cMatrix_trace_mul_le_of_le_posSemidef_left (W := TA) (A := B) (B := Bn) hTA hB_le_Bn
    exact htrace_le.trans hbound_Bn
