-- Prove2me | solution 1 for QIT.State.sandwichedRenyiPSDReferenceHighAlphaFinite_supportCompress_eq
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:43:41.5903+00:00
-- url     : https://prove2.me/submissions/639181c1-6e79-48e2-a7bb-a2916b5acce3

import Definitions.hex_0e.hex_48.Def_QIT_Information_Renyi_FrankLieb_DPI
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
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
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
import Theorems.hex_09.hex_3a.Thm_QIT_cMatrix_rpow_psdSupportCompress_reconstruct_self
import Theorems.hex_e1.hex_e0.Thm_QIT_psdSupportIndex_nonempty_of_trace_one_supports
import Theorems.hex_1f.hex_dc.Thm_QIT_psdTracePower_isometry_conj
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













































































theorem psdSupportCompressedState_support_nonempty
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    Nonempty (psdSupportIndex σ hσ) :=
  psdSupportIndex_nonempty_of_trace_one_supports
    ρ.pos hσ ρ.trace_eq_one hSupport


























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
# Frank--Lieb DPI assembly

Low- and high-alpha PSD-reference sandwiched Renyi data-processing assembly,
including the source-facing extended-real theorem.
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















/-! ### Source regularization surface for singular PSD references -/













































































































































































































theorem psdSupportCompressedState_support_nonempty
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ) :
    Nonempty (psdSupportIndex σ hσ) :=
  _root_.QIT.psdSupportCompressedState_support_nonempty ρ hσ hSupport







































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
# Frank--Lieb DPI assembly

Low- and high-alpha PSD-reference sandwiched Renyi data-processing assembly,
including the source-facing extended-real theorem.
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















/-! ### Source regularization surface for singular PSD references -/

theorem solution
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    (hSupport : Matrix.Supports ρ.matrix σ)
    (α : ℝ) (hα : 1 < α) :
    sandwichedRenyiPSDReferenceHighAlphaFinite ρ σ hσ α =
      sandwichedRenyiPSDReferenceHighAlphaFinite
        (QIT.State.psdSupportCompressedState ρ hσ hSupport)
        (psdSupportCompress σ hσ σ)
        (QIT.State.psdSupportCompressedState_reference_posDef hσ).posSemidef α := by
  classical
  letI : Nonempty (psdSupportIndex σ hσ) :=
    QIT.State.psdSupportCompressedState_support_nonempty ρ hσ hSupport
  let V : Matrix a (psdSupportIndex σ hσ) ℂ := psdSupportIsometry σ hσ
  let ρc : State (psdSupportIndex σ hσ) :=
    QIT.State.psdSupportCompressedState ρ hσ hSupport
  let σc : CMatrix (psdSupportIndex σ hσ) :=
    psdSupportCompress σ hσ σ
  let s : ℝ := (1 - α) / (2 * α)
  have hα_pos : 0 < α := lt_trans zero_lt_one hα
  have hs_ne : s ≠ 0 := by
    dsimp [s]
    field_simp [ne_of_gt hα_pos]
    linarith
  have hV : Matrix.conjTranspose V * V =
      (1 : CMatrix (psdSupportIndex σ hσ)) := by
    simpa [V] using psdSupportIsometry_isometry σ hσ
  have hρ_embed :
      V * ρc.matrix * Matrix.conjTranspose V = ρ.matrix := by
    simpa [V, ρc, QIT.State.psdSupportCompressedState_matrix] using
      psdSupportCompress_reconstruct_of_supports
        (M := ρ.matrix) (N := σ) ρ.pos hσ hSupport
  have hpow_embed :
      V * CFC.rpow σc s * Matrix.conjTranspose V = CFC.rpow σ s := by
    simpa [V, σc, s] using
      _root_.QIT.cMatrix_rpow_psdSupportCompress_reconstruct_self
        σ hσ hs_ne
  have hinner_embed :
      V * sandwichedRenyiReferenceInner ρc σc α *
          Matrix.conjTranspose V =
        sandwichedRenyiReferenceInner ρ σ α := by
    unfold sandwichedRenyiReferenceInner
    dsimp [ρc, σc, s]
    let P : CMatrix (psdSupportIndex σ hσ) := CFC.rpow σc s
    let R : CMatrix (psdSupportIndex σ hσ) := ρc.matrix
    have halg :
        V * (P * R * P) * Matrix.conjTranspose V =
          (V * P * Matrix.conjTranspose V) *
            (V * R * Matrix.conjTranspose V) *
            (V * P * Matrix.conjTranspose V) := by
      symm
      calc
        (V * P * Matrix.conjTranspose V) *
            (V * R * Matrix.conjTranspose V) *
            (V * P * Matrix.conjTranspose V) =
          V * P * (Matrix.conjTranspose V * V) * R *
            (Matrix.conjTranspose V * V) * P *
            Matrix.conjTranspose V := by
              simp [Matrix.mul_assoc]
        _ = V * P * R * P * Matrix.conjTranspose V := by
              rw [hV]
              simp [Matrix.mul_assoc]
        _ = V * (P * R * P) * Matrix.conjTranspose V := by
              simp [Matrix.mul_assoc]
    calc
      V * (CFC.rpow σc s * ρc.matrix * CFC.rpow σc s) *
          Matrix.conjTranspose V =
        (V * CFC.rpow σc s * Matrix.conjTranspose V) *
          (V * ρc.matrix * Matrix.conjTranspose V) *
          (V * CFC.rpow σc s * Matrix.conjTranspose V) := by
            simpa [P, R] using halg
      _ = CFC.rpow σ s * ρ.matrix * CFC.rpow σ s := by
            rw [hpow_embed, hρ_embed]
  let A : CMatrix (psdSupportIndex σ hσ) :=
    sandwichedRenyiReferenceInner ρc σc α
  have hA : A.PosSemidef := by
    simpa [A, ρc, σc] using
      sandwichedRenyiReferenceInner_posSemidef
        ρc (QIT.State.psdSupportCompressedState_reference_posDef hσ).posSemidef α
  have hpower :
      psdTracePower (sandwichedRenyiReferenceInner ρ σ α)
          (sandwichedRenyiReferenceInner_posSemidef ρ hσ α) α =
        psdTracePower A hA α := by
    have hiso :=
      _root_.QIT.psdTracePower_isometry_conj
        (V := V) hA hV (p := α) hα_pos
    have hVA :
        V * A * Matrix.conjTranspose V =
          sandwichedRenyiReferenceInner ρ σ α := by
      simpa [A] using hinner_embed
    simpa [A, hVA] using hiso
  simpa [sandwichedRenyiPSDReferenceHighAlphaFinite, A, ρc, σc] using
    congrArg (fun t : ℝ => (1 / (α - 1)) * log2 t) hpower
