-- Prove2me | solution 1 for QIT.epsteinDualObjective_traceTerm_concave
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:48:46.378132+00:00
-- url     : https://prove2.me/submissions/bd43008c-94f0-47c2-814f-8164eeeca279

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
import Theorems.hex_04.hex_a9.Thm_QIT_cMatrix_rpow_transpose_nonneg
import Theorems.hex_c0.hex_9f.Thm_QIT_epstein_traceTerm_tensor_trace_transpose
import Theorems.hex_87.hex_d9.Thm_QIT_liebAndo_tensorWeightedTraceConcavity_posSemidef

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

namespace QIT

universe u v w

noncomputable section

variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype c] [DecidableEq c]



omit [DecidableEq a] in
/-- The vectorized Epstein weight is positive semidefinite. -/
theorem cMatrixVecWeight_posSemidef (K : CMatrix a) :
    (cMatrixVecWeight K).PosSemidef := by
  simpa [cMatrixVecWeight] using rankOneMatrix_pos (fun p : a × a => K p.1 p.2)



omit [DecidableEq a] in
/-- Real-part version of `epstein_traceTerm_tensor_trace_transpose`. -/
theorem epstein_traceTerm_tensor_trace_transpose_re (K A B : CMatrix a) :
    ((((star K * A * K) * B).trace).re) =
      (((cMatrixVecWeight K * Matrix.kronecker A B.transpose).trace).re) := by
  exact congrArg Complex.re (epstein_traceTerm_tensor_trace_transpose K A B)














omit [Fintype a] [DecidableEq a] in
/-- The local complex-scalar matrix convex-combination notation agrees with
the ambient real vector-space convex combination. -/
theorem cMatrixConvexCombination_eq_real_smul
    (t : ℝ) (A B : CMatrix a) :
    cMatrixConvexCombination t A B = t • A + (1 - t) • B := by
  ext i j
  simp [cMatrixConvexCombination]

























































end

end QIT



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
    (K σ₁ σ₂ X₁ X₂ : CMatrix a)
    {c t : ℝ} (hc_pos : 0 < c) (hc_lt_one : c < 1)
    (hσ₁ : σ₁.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    (hX₁ : X₁.PosSemidef) (hX₂ : X₂.PosSemidef)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * ((((star K * CFC.rpow σ₁ c * K) *
              CFC.rpow X₁ (1 - c)).trace).re) +
          (1 - t) * ((((star K * CFC.rpow σ₂ c * K) *
              CFC.rpow X₂ (1 - c)).trace).re) ≤
        ((((star K * CFC.rpow (cMatrixConvexCombination t σ₁ σ₂) c * K) *
            CFC.rpow (cMatrixConvexCombination t X₁ X₂) (1 - c)).trace).re) := by
  let p : ℝ≥0 := ⟨c, hc_pos.le⟩
  have hp : p ∈ Set.Ioo (0 : ℝ≥0) 1 := by
    constructor
    · exact_mod_cast hc_pos
    · exact_mod_cast hc_lt_one
  have hX₁T : X₁.transpose.PosSemidef := hX₁.transpose
  have hX₂T : X₂.transpose.PosSemidef := hX₂.transpose
  have hW : (cMatrixVecWeight K).PosSemidef := cMatrixVecWeight_posSemidef K
  have htensor :=
    liebAndo_tensorWeightedTraceConcavity_posSemidef
      (a := a) (b := a) (p := p) hp
      (A₁ := σ₁) (A₂ := σ₂)
      (B₁ := X₁.transpose) (B₂ := X₂.transpose)
      (W := cMatrixVecWeight K)
      hσ₁ hσ₂ hX₁T hX₂T hW ht0 ht1
  have h1c_nonneg : 0 ≤ 1 - c := sub_nonneg.mpr hc_lt_one.le
  have hX₁powT :
      CFC.rpow X₁.transpose (1 - (p : ℝ)) =
        (CFC.rpow X₁ (1 - c)).transpose := by
    simpa [p] using cMatrix_rpow_transpose_nonneg (A := X₁) hX₁ h1c_nonneg
  have hX₂powT :
      CFC.rpow X₂.transpose (1 - (p : ℝ)) =
        (CFC.rpow X₂ (1 - c)).transpose := by
    simpa [p] using cMatrix_rpow_transpose_nonneg (A := X₂) hX₂ h1c_nonneg
  have hXmix : (cMatrixConvexCombination t X₁ X₂).PosSemidef :=
    cMatrixConvexCombination_posSemidef hX₁ hX₂ ht0 ht1
  have hXmixT :
      t • X₁.transpose + (1 - t) • X₂.transpose =
        (cMatrixConvexCombination t X₁ X₂).transpose := by
    ext i j
    simp [cMatrixConvexCombination]
  have hXmixpowT :
      CFC.rpow (t • X₁.transpose + (1 - t) • X₂.transpose) (1 - (p : ℝ)) =
        (CFC.rpow (cMatrixConvexCombination t X₁ X₂) (1 - c)).transpose := by
    rw [hXmixT]
    simpa [p] using
      cMatrix_rpow_transpose_nonneg
        (A := cMatrixConvexCombination t X₁ X₂) hXmix h1c_nonneg
  have hσmix :
      t • σ₁ + (1 - t) • σ₂ = cMatrixConvexCombination t σ₁ σ₂ :=
    (cMatrixConvexCombination_eq_real_smul t σ₁ σ₂).symm
  have htrace₁ :=
    epstein_traceTerm_tensor_trace_transpose_re K
      (CFC.rpow σ₁ c) (CFC.rpow X₁ (1 - c))
  have htrace₂ :=
    epstein_traceTerm_tensor_trace_transpose_re K
      (CFC.rpow σ₂ c) (CFC.rpow X₂ (1 - c))
  have htracet :=
    epstein_traceTerm_tensor_trace_transpose_re K
      (CFC.rpow (cMatrixConvexCombination t σ₁ σ₂) c)
      (CFC.rpow (cMatrixConvexCombination t X₁ X₂) (1 - c))
  have htensor' := htensor
  rw [hX₁powT, hX₂powT, hXmixpowT, hσmix] at htensor'
  have hpcoe : (p : ℝ) = c := rfl
  rw [hpcoe] at htensor'
  rw [htrace₁, htrace₂, htracet]
  simpa using htensor'
