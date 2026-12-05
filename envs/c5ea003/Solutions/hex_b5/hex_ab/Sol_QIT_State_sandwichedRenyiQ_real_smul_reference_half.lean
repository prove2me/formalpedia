-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_real_smul_reference_half
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:47:35.315407+00:00
-- url     : https://prove2.me/submissions/0fed97c0-6fce-46be-915e-610f2162d1f3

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
import Theorems.hex_22.hex_48.Thm_QIT_cMatrix_rpow_real_smul_posSemidef_schatten
namespace QIT.RenyiDPI.Statement
end QIT.RenyiDPI.Statement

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


open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

namespace QIT

universe u v

noncomputable section

variable {a b : Type u} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

















namespace Classical



end Classical

namespace State





































































/-- The matrix-level `Q` functional is the power trace of the matrix-reference
sandwiched Renyi inner operator. -/
theorem sandwichedRenyiQ_eq_psdTracePower_referenceInner
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef) (α : ℝ) :
    sandwichedRenyiQ ρ.matrix σ ρ.pos hσ α =
      psdTracePower (sandwichedRenyiReferenceInner ρ σ α)
        (sandwichedRenyiReferenceInner_posSemidef ρ hσ α) α := by
  unfold sandwichedRenyiQ sandwichedRenyiReferenceInner psdTracePower
  rfl

























/-- Scaling the matrix reference scales the sandwiched inner operator by the
two reference-side power factors. -/
theorem sandwichedRenyiReferenceInner_real_smul_reference
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) (α : ℝ) :
    let s : ℝ := (1 - α) / (2 * α)
    sandwichedRenyiReferenceInner ρ (lambda • σ : CMatrix a) α =
      ((lambda ^ s * lambda ^ s : ℝ) •
        sandwichedRenyiReferenceInner ρ σ α : CMatrix a) := by
  intro s
  unfold sandwichedRenyiReferenceInner
  change
    CFC.rpow (lambda • σ : CMatrix a) s * ρ.matrix *
        CFC.rpow (lambda • σ : CMatrix a) s =
      ((lambda ^ s * lambda ^ s : ℝ) •
        (CFC.rpow σ s * ρ.matrix * CFC.rpow σ s) : CMatrix a)
  rw [cMatrix_rpow_real_smul_posSemidef_schatten hσ hlambda]
  simp [smul_smul, mul_assoc]

/-- Trace-power form of reference scaling for the matrix-reference sandwiched
inner operator. -/
theorem sandwichedRenyiReferenceInner_psdTracePower_real_smul_reference
    (ρ : State a) {σ : CMatrix a} (hσ : σ.PosSemidef)
    {lambda : ℝ} (hlambda : 0 ≤ lambda) (α : ℝ) :
    let s : ℝ := (1 - α) / (2 * α)
    psdTracePower
        (sandwichedRenyiReferenceInner ρ (lambda • σ : CMatrix a) α)
        (sandwichedRenyiReferenceInner_posSemidef ρ
          (Matrix.PosSemidef.smul hσ hlambda) α)
        α =
      ((lambda ^ s * lambda ^ s) ^ α) *
        psdTracePower
          (sandwichedRenyiReferenceInner ρ σ α)
          (sandwichedRenyiReferenceInner_posSemidef ρ hσ α)
          α := by
  intro s
  have hfactor_nonneg : 0 ≤ lambda ^ s * lambda ^ s :=
    mul_nonneg (Real.rpow_nonneg hlambda s) (Real.rpow_nonneg hlambda s)
  unfold psdTracePower
  rw [sandwichedRenyiReferenceInner_real_smul_reference ρ hσ hlambda α]
  rw [cMatrix_rpow_real_smul_posSemidef_schatten
    (sandwichedRenyiReferenceInner_posSemidef ρ hσ α) hfactor_nonneg]
  rw [Matrix.trace_smul]
  simp



























end State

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
    {lambda : ℝ} (hlambda : 0 < lambda) :
    sandwichedRenyiQ ρ.matrix (lambda • σ : CMatrix a)
        ρ.pos (Matrix.PosSemidef.smul hσ (le_of_lt hlambda)) (1 / 2 : ℝ) =
      lambda ^ (1 / 2 : ℝ) *
        sandwichedRenyiQ ρ.matrix σ ρ.pos hσ (1 / 2 : ℝ) := by
  have hlambda_nonneg : 0 ≤ lambda := le_of_lt hlambda
  have hscale :=
    sandwichedRenyiReferenceInner_psdTracePower_real_smul_reference
      ρ hσ hlambda_nonneg (1 / 2 : ℝ)
  have hfactor :
      ((lambda ^ ((1 - (1 / 2 : ℝ)) / (2 * (1 / 2 : ℝ))) *
          lambda ^ ((1 - (1 / 2 : ℝ)) / (2 * (1 / 2 : ℝ)))) ^
          (1 / 2 : ℝ)) =
        lambda ^ (1 / 2 : ℝ) := by
    have hs : (1 - (1 / 2 : ℝ)) / (2 * (1 / 2 : ℝ)) = (1 / 2 : ℝ) := by
      norm_num
    have hmul : lambda ^ (1 / 2 : ℝ) * lambda ^ (1 / 2 : ℝ) = lambda := by
      calc
        lambda ^ (1 / 2 : ℝ) * lambda ^ (1 / 2 : ℝ) =
            lambda ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by
              rw [Real.rpow_add hlambda]
        _ = lambda := by norm_num
    rw [hs, hmul]
  have hfactor' :
      ((lambda ^ (1 - (1 / 2 : ℝ)) *
          lambda ^ (1 - (1 / 2 : ℝ))) ^
          (1 / 2 : ℝ)) =
        lambda ^ (1 / 2 : ℝ) := by
    have hone_sub : 1 - (1 / 2 : ℝ) = (1 / 2 : ℝ) := by
      norm_num
    have hmul : lambda ^ (1 / 2 : ℝ) * lambda ^ (1 / 2 : ℝ) = lambda := by
      calc
        lambda ^ (1 / 2 : ℝ) * lambda ^ (1 / 2 : ℝ) =
            lambda ^ ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by
              rw [Real.rpow_add hlambda]
        _ = lambda := by norm_num
    rw [hone_sub, hmul]
  have hfactor_two :
      ((lambda ^ (1 - (2 : ℝ)⁻¹) *
          lambda ^ (1 - (2 : ℝ)⁻¹)) ^
          ((2 : ℝ)⁻¹)) =
        lambda ^ ((2 : ℝ)⁻¹) := by
    have hone_sub : 1 - (2 : ℝ)⁻¹ = ((2 : ℝ)⁻¹) := by
      norm_num
    have hmul : lambda ^ ((2 : ℝ)⁻¹) * lambda ^ ((2 : ℝ)⁻¹) = lambda := by
      calc
        lambda ^ ((2 : ℝ)⁻¹) * lambda ^ ((2 : ℝ)⁻¹) =
            lambda ^ (((2 : ℝ)⁻¹) + ((2 : ℝ)⁻¹)) := by
              rw [Real.rpow_add hlambda]
        _ = lambda := by norm_num
    rw [hone_sub, hmul]
  rw [sandwichedRenyiQ_eq_psdTracePower_referenceInner,
    sandwichedRenyiQ_eq_psdTracePower_referenceInner]
  exact hscale.trans (by
    dsimp
    rw [hfactor])
