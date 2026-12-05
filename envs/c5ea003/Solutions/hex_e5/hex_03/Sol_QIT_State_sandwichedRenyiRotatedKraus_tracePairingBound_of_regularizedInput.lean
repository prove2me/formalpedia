-- Prove2me | solution 1 for QIT.State.sandwichedRenyiRotatedKraus_tracePairingBound_of_regularizedInput
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:49:23.655515+00:00
-- url     : https://prove2.me/submissions/7bd57144-2728-43a8-9254-876d8d0894eb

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
import Theorems.hex_1f.hex_7a.Thm_QIT_State_sandwichedRenyiRotatedKraus_tracePairingBound_of_posDef
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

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



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/
















/-!
# Sandwiched Renyi DPI domain support

Finite/PSD domain APIs, interpolation kernels, MatrixMap support, classical
finite-channel power inequalities, and dual-parameter algebra.
-/

section

open scoped ComplexOrder MatrixOrder NNReal

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

section ComplexInterpolation











end ComplexInterpolation



































namespace MatrixMap

section L2OperatorEndpoint

open scoped Matrix.Norms.L2Operator





















end L2OperatorEndpoint





















end MatrixMap

section ClassicalPower

variable {ι : Type*} [Fintype ι]















end ClassicalPower

namespace Classical









end Classical

namespace State



omit [Fintype a] in
theorem cMatrix_le_add_pos_smul_one {A : CMatrix a}
    {ε : ℝ} (hε : 0 < ε) :
    A ≤ A + ε • (1 : CMatrix a) := by
  rw [Matrix.le_iff]
  have hpos : (ε • (1 : CMatrix a)).PosSemidef :=
    (cMatrix_real_smul_one_posDef_local (a := a) hε).posSemidef
  simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hpos





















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
    (α q : ℝ) (hpq : α.HolderConjugate q)
    {A : CMatrix a} (hA : A.PosSemidef) {B : CMatrix b} (hB : B.PosDef)
    (hBq : psdTracePower B hB.posSemidef q ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    (((MatrixMap.ofKraus
        (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) A) *
        B).trace).re ≤
      psdSchattenPNorm (A + ε • (1 : CMatrix a))
        (cMatrix_posSemidef_add_pos_smul_one_posDef hA hε).posSemidef
        ⟨α, hpq.pos⟩ := by
  let L : κ → Matrix b a ℂ :=
    sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α
  let Aε : CMatrix a := A + ε • (1 : CMatrix a)
  have hAε : Aε.PosDef := by
    simpa [Aε] using cMatrix_posSemidef_add_pos_smul_one_posDef hA hε
  have hA_le : A ≤ Aε := by
    simpa [Aε] using cMatrix_le_add_pos_smul_one (a := a) (A := A) hε
  have hTA_le : MatrixMap.ofKraus L A ≤ MatrixMap.ofKraus L Aε := by
    rw [Matrix.le_iff] at hA_le ⊢
    have hpos :
        (MatrixMap.ofKraus L (Aε - A)).PosSemidef :=
      MatrixMap.ofKraus_mapsPositive L (Aε - A) hA_le
    simpa [map_sub] using hpos
  have htrace_order :
      (((MatrixMap.ofKraus L A) * B).trace).re ≤
        (((MatrixMap.ofKraus L Aε) * B).trace).re := by
    have hcomm_left :
        (((MatrixMap.ofKraus L A) * B).trace).re =
          ((B * MatrixMap.ofKraus L A).trace).re := by
      rw [Matrix.trace_mul_comm]
    have hcomm_right :
        (((MatrixMap.ofKraus L Aε) * B).trace).re =
          ((B * MatrixMap.ofKraus L Aε).trace).re := by
      rw [Matrix.trace_mul_comm]
    rw [hcomm_left, hcomm_right]
    exact cMatrix_trace_mul_le_of_le_posSemidef_left (W := B)
      (A := MatrixMap.ofKraus L A)
      (B := MatrixMap.ofKraus L Aε) hB.posSemidef hTA_le
  have hbeigi :
      (((MatrixMap.ofKraus
          (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) Aε) *
          B).trace).re ≤
        psdSchattenPNorm Aε hAε.posSemidef ⟨α, hpq.pos⟩ := by
    simpa [L, Aε] using
      sandwichedRenyiRotatedKraus_tracePairingBound_of_posDef
        K σ Φ hK hσ hσΦ α q hpq hAε hB hBq
  exact htrace_order.trans (by simpa [L, Aε] using hbeigi)
