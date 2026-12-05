-- Prove2me | solution 1 for QIT.State.sandwichedRenyiInner_tracePower_le_of_one_lt_channel
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:52:01.84929+00:00
-- url     : https://prove2.me/submissions/728c6864-9776-439d-8109-1222400c0900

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
import Theorems.hex_32.hex_9c.Thm_QIT_State_sandwichedRenyiReferenceInner_ne_zero_of_reference_posDef
import Theorems.hex_5a.hex_30.Thm_QIT_State_sandwichedRenyiRotatedKrausAdjoint_qBall_of_tracePairingBound
import Theorems.hex_8f.hex_cf.Thm_QIT_State_sandwichedRenyiRotatedKraus_tracePairingBound_of_psdTracePower_le_one
import Theorems.hex_c6.hex_ee.Thm_QIT_State_sandwichedRenyi_traceHolderUnitBall_le_of_rotatedKrausAdjoint_qBall
import Theorems.hex_5a.hex_4f.Thm_QIT_psdTraceHolderUnitBall_isGreatest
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



























































































































/-- To prove a PSD Schatten `p`-norm bound from the Holder variational formula,
it suffices to bound every normalized PSD `q`-unit-ball trace pairing.

This is the reusable variational handoff needed by the sandwiched-Renyi DPI
route: the channel-specific work can focus on transporting arbitrary positive
dual witnesses through the Heisenberg adjoint. -/
theorem psdSchattenPNorm_le_of_traceHolderUnitBall_le
    {b : Type v} [Fintype b] [DecidableEq b]
    {M : CMatrix a} {N : CMatrix b} (hM : M.PosSemidef) (hN : N.PosSemidef)
    {p q : ℝ} (hpq : p.HolderConjugate q)
    (hbound : ∀ B : CMatrix a, ∀ hB : B.PosSemidef,
      psdTracePower B hB q ≤ 1 →
        ((M * B).trace).re ≤ psdSchattenPNorm N hN ⟨p, hpq.pos⟩) :
    psdSchattenPNorm M hM ⟨p, hpq.pos⟩ ≤
      psdSchattenPNorm N hN ⟨p, hpq.pos⟩ := by
  rcases (psdTraceHolderUnitBall_isGreatest hM hpq).1 with ⟨B, hB, hBq, hval⟩
  rw [hval]
  exact hbound B hB hBq













/-- A PSD Schatten `p`-norm inequality implies the matching `p`-power trace
inequality when both power traces are strictly positive. -/
theorem psdTracePower_le_of_psdSchattenPNorm_le
    {b : Type v} [Fintype b] [DecidableEq b]
    {M : CMatrix a} {N : CMatrix b} (hM : M.PosSemidef) (hN : N.PosSemidef)
    {p : ℝ} (hp : 0 < p)
    (hMpos : 0 < psdTracePower M hM p)
    (hNpos : 0 < psdTracePower N hN p)
    (hnorm : psdSchattenPNorm M hM ⟨p, hp⟩ ≤ psdSchattenPNorm N hN ⟨p, hp⟩) :
    psdTracePower M hM p ≤ psdTracePower N hN p := by
  rw [psdSchattenPNorm, Internal.psdSchattenExpression] at hnorm
  exact (Real.rpow_le_rpow_iff (le_of_lt hMpos) (le_of_lt hNpos)
    (one_div_pos.2 hp)).mp hnorm

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Quantum Renyi divergences

Petz and sandwiched Renyi divergences defined via `CFC.rpow`, plus their
tensor-power additivity under `State.prod` (Kronecker product). This is the
FQAEP engine layer — the Renyi family is the workhorse of the finite-N AEP
and one-shot decoupling bounds.

The definitions expose positive-definite input witnesses and order-domain
witnesses `0 < α`, `α ≠ 1` as API preconditions. The witnesses are not
computationally used by `CFC.rpow`, but they keep downstream theorem
statements aligned with the mathematical domain.
-/

section

open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a b : Type u} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

















namespace Classical



end Classical

namespace State























































































/-- A positive-definite matrix reference gives a strictly positive
matrix-reference sandwiched power trace, without requiring the state itself to
be full-rank. -/
theorem sandwichedRenyiReferenceInner_psdTracePower_pos_of_reference_posDef
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosDef) (α : ℝ) :
    0 <
      psdTracePower (sandwichedRenyiReferenceInner ρ σ α)
        (sandwichedRenyiReferenceInner_posSemidef ρ hσ.posSemidef α) α :=
  psdTracePower_pos_of_ne_zero
    (sandwichedRenyiReferenceInner ρ σ α)
    (sandwichedRenyiReferenceInner_posSemidef ρ hσ.posSemidef α)
    (sandwichedRenyiReferenceInner_ne_zero_of_reference_posDef ρ hσ α)

/-- A positive-definite state reference gives a strictly positive sandwiched
power trace, without requiring the input state itself to be full-rank. -/
theorem sandwichedRenyiInner_psdTracePower_pos_of_reference_posDef
    (ρ σ : State a) (hσ : σ.matrix.PosDef) (α : ℝ) :
    0 <
      psdTracePower (sandwichedRenyiInner ρ σ α)
        (sandwichedRenyiInner_posSemidef ρ σ α) α := by
  simpa [sandwichedRenyiInner, sandwichedRenyiReferenceInner] using
    sandwichedRenyiReferenceInner_psdTracePower_pos_of_reference_posDef
      ρ (σ := σ.matrix) hσ α



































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

section

open scoped ComplexOrder MatrixOrder NNReal

open Matrix

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]

namespace State

open RenyiDPI.Statement





















































































































section BeigiInputOperatorEndpoint

open scoped Matrix.Norms.L2Operator











end BeigiInputOperatorEndpoint





section BeigiClosedStripBoundedness

open scoped Matrix.Norms.L2Operator























end BeigiClosedStripBoundedness









































































































/-- Beigi weighted-map `q`-unit-ball contraction for the rotated Heisenberg
adjoint, in the full-rank reference domain.

This is the first non-circular channel-specific contraction theorem in the
α > 1 DPI route: the proof uses the normalized PSD trace-pairing theorem and
Schatten duality, not a DPI or contraction hypothesis. -/
theorem sandwichedRenyiRotatedKrausAdjoint_qBall_of_beigi
    {κ : Type*} [Fintype κ] [DecidableEq κ] (K : κ → Matrix b a ℂ)
    (σ : State a) (Φ : Channel a b) (hK : Φ.map = MatrixMap.ofKraus K)
    (hσ : σ.matrix.PosDef) (hσΦ : (Φ.applyState σ).matrix.PosDef)
    (α q : ℝ) (hα_gt_one : 1 < α) (hpq : α.HolderConjugate q)
    {B : CMatrix b} (hB : B.PosSemidef)
    (hBq : psdTracePower B hB q ≤ 1) :
    psdTracePower
        (MatrixMap.krausAdjoint
          (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) B)
        (MatrixMap.krausAdjoint_mapsPositive
          (sandwichedRenyiRotatedKraus σ (Φ.applyState σ) K α) B hB) q ≤
      1 := by
  exact
    sandwichedRenyiRotatedKrausAdjoint_qBall_of_tracePairingBound
      K σ (Φ.applyState σ) α q hpq hB
      (fun A hA =>
        sandwichedRenyiRotatedKraus_tracePairingBound_of_psdTracePower_le_one
          K σ Φ hK hσ hσΦ α q hα_gt_one hpq hA hB hBq)



































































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
    (ρ σ : State a) (Φ : Channel a b)
    (hσ : σ.matrix.PosDef)
    (hσΦ : (Φ.applyState σ).matrix.PosDef)
    (α : ℝ) (hα_gt_one : 1 < α) :
    psdTracePower (sandwichedRenyiInner (Φ.applyState ρ) (Φ.applyState σ) α)
        (sandwichedRenyiInner_posSemidef (Φ.applyState ρ) (Φ.applyState σ) α) α ≤
      psdTracePower (sandwichedRenyiInner ρ σ α)
        (sandwichedRenyiInner_posSemidef ρ σ α) α := by
  classical
  obtain ⟨K, hK⟩ :=
    MatrixMap.exists_kraus_of_choi_psd Φ.map Φ.completelyPositive
  let q : ℝ := Real.conjExponent α
  have hpq : α.HolderConjugate q :=
    Real.HolderConjugate.conjExponent hα_gt_one
  have hnorm :
      psdSchattenPNorm
          (sandwichedRenyiInner (Φ.applyState ρ) (Φ.applyState σ) α)
          (sandwichedRenyiInner_posSemidef (Φ.applyState ρ) (Φ.applyState σ) α)
          ⟨α, lt_trans zero_lt_one hα_gt_one⟩ ≤
        psdSchattenPNorm (sandwichedRenyiInner ρ σ α)
          (sandwichedRenyiInner_posSemidef ρ σ α)
          ⟨α, lt_trans zero_lt_one hα_gt_one⟩ :=
    psdSchattenPNorm_le_of_traceHolderUnitBall_le
      (sandwichedRenyiInner_posSemidef (Φ.applyState ρ) (Φ.applyState σ) α)
      (sandwichedRenyiInner_posSemidef ρ σ α)
      hpq
      (fun B hB hBq =>
        sandwichedRenyi_traceHolderUnitBall_le_of_rotatedKrausAdjoint_qBall
          K ρ σ Φ hK hσ α q hpq
          (fun B hB hBq =>
            sandwichedRenyiRotatedKrausAdjoint_qBall_of_beigi
              K σ Φ hK hσ hσΦ α q hα_gt_one hpq hB hBq)
          B hB hBq)
  exact
    psdTracePower_le_of_psdSchattenPNorm_le
      (sandwichedRenyiInner_posSemidef (Φ.applyState ρ) (Φ.applyState σ) α)
      (sandwichedRenyiInner_posSemidef ρ σ α)
      (lt_trans zero_lt_one hα_gt_one)
      (sandwichedRenyiInner_psdTracePower_pos_of_reference_posDef
        (Φ.applyState ρ) (Φ.applyState σ) hσΦ α)
      (sandwichedRenyiInner_psdTracePower_pos_of_reference_posDef ρ σ hσ α)
      hnorm
