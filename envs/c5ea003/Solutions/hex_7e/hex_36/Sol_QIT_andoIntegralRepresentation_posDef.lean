-- Prove2me | solution 1 for QIT.andoIntegralRepresentation_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:40:37.213302+00:00
-- url     : https://prove2.me/submissions/e4cc2f72-eb5a-43ae-b429-da588d4c0681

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
import Theorems.hex_5e.hex_27.Thm_QIT_audenaertRpowIntegrand_kronecker_inv_mul_right_eq_ando
import Theorems.hex_2c.hex_39.Thm_QIT_cMatrix_rpow_kronecker_inv_mul_right_eq_tensor_one_sub

attribute [local instance] QIT.cMatrixCStarAlgebra

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/


















/-!
# Audenaert fractional-power resolvent API

This module packages the mathlib CFC existential-measure representation for
finite complex matrices and adds the resolvent bridge used in Audenaert's
Appendix A argument.  The measure theorem is intentionally restricted to
`p ∈ (0, 1)`; the endpoint facts for `0` and `1` are exposed separately.

The source proof uses this fractional-power/resolvent reduction before the
block-decomposition positivity argument
[Audenaert2006QuantumChernoff, audenaert-2006-quantum-chernoff.tex:478-550].
-/


open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator
open Matrix MeasureTheory Set intervalIntegral

namespace QIT

universe u v

noncomputable section







variable {a : Type u} [Fintype a] [DecidableEq a]

























































































































/-- Existential fractional-power integral representation specialized to finite `CMatrix`.

The measure is chosen once from `p`; the two fields expose integrability and
the `CFC.rpow` equality for every PSD matrix.
-/
theorem audenaertRpowIntegralRepresentation {p : ℝ≥0}
    (hp : p ∈ Set.Ioo (0 : ℝ≥0) 1) :
    ∃ μ : Measure ℝ,
      (∀ ⦃A : CMatrix a⦄, A.PosSemidef →
        IntegrableOn (fun r : ℝ => audenaertRpowIntegrand (p : ℝ) r A) (Set.Ioi 0) μ) ∧
      (∀ ⦃A : CMatrix a⦄, A.PosSemidef →
        CFC.rpow A (p : ℝ) =
          ∫ r in Set.Ioi 0, audenaertRpowIntegrand (p : ℝ) r A ∂μ) := by
  obtain ⟨μ, hμ⟩ :=
    CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁
      (A := CMatrix a) (p := p) hp
  refine ⟨μ, ?_, ?_⟩
  · intro A hA
    exact (hμ A (Matrix.nonneg_iff_posSemidef.mpr hA)).1
  · intro A hA
    have hpow := (hμ A (Matrix.nonneg_iff_posSemidef.mpr hA)).2
    exact (CFC.nnrpow_eq_rpow hp.1 (a := A)).symm.trans hpow



























namespace HypothesisTesting
namespace Audenaert



end Audenaert
end HypothesisTesting

end

end QIT



/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Frank--Lieb scalar and operator support

Low-level scalar, matrix, integral, and operator inequality support for the
Frank--Lieb sandwiched Renyi route.
-/

section

open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

universe u v w

namespace Matrix

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]





end

end Matrix

namespace QIT

noncomputable section

open MeasureTheory

variable {a : Type u} [Fintype a] [DecidableEq a]





/-- Integrability is preserved by right-multiplication with a fixed complex
matrix. -/
public theorem cMatrix_integrableOn_mul_right
    {μ : Measure ℝ} {s : Set ℝ} {f : ℝ → CMatrix a}
    (hf : IntegrableOn f s μ) (R : CMatrix a) :
    IntegrableOn (fun r => f r * R) s μ := by
  have hf' : Integrable f (μ.restrict s) := by
    simpa [IntegrableOn] using hf
  have h :=
    (ContinuousLinearMap.mulLeftRight ℝ (CMatrix a) (1 : CMatrix a) R).integrable_comp hf'
  simpa [ContinuousLinearMap.mulLeftRight_apply, IntegrableOn] using h

/-- Right-multiplication by a fixed matrix commutes with Bochner integration. -/
public theorem cMatrix_setIntegral_mul_right
    {μ : Measure ℝ} {s : Set ℝ} {f : ℝ → CMatrix a}
    (hf : IntegrableOn f s μ) (R : CMatrix a) :
    (∫ r in s, f r ∂μ) * R = ∫ r in s, f r * R ∂μ := by
  have hf' : Integrable f (μ.restrict s) := by
    simpa [IntegrableOn] using hf
  have h :=
    (ContinuousLinearMap.mulLeftRight ℝ (CMatrix a) (1 : CMatrix a) R).integral_comp_comm hf'
  simpa [ContinuousLinearMap.mulLeftRight_apply] using h.symm





























































end

end QIT

end

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/










/-!
# Frank--Lieb scalar and operator support

Low-level scalar, matrix, integral, and operator inequality support for the
Frank--Lieb sandwiched Renyi route.
-/



open scoped ComplexOrder MatrixOrder NNReal Topology Matrix.Norms.L2Operator

universe u v w

namespace Matrix

noncomputable section

variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]





end

end Matrix

open QIT



open MeasureTheory

variable {a : Type u} [Fintype a] [DecidableEq a]

public theorem solution
    {b : Type v} [Fintype b] [DecidableEq b]
    {p : ℝ≥0} (hp : p ∈ Set.Ioo (0 : ℝ≥0) 1) :
    ∃ μ : Measure ℝ,
      (∀ ⦃A : CMatrix a⦄ ⦃B : CMatrix b⦄,
        A.PosSemidef → B.PosDef →
        IntegrableOn (fun r : ℝ => (r ^ ((p : ℝ) - 1)) •
          Matrix.andoResolventIntegrand (a := a) (b := b) r A B)
          (Set.Ioi 0) μ) ∧
      (∀ ⦃A : CMatrix a⦄ ⦃B : CMatrix b⦄,
        A.PosSemidef → B.PosDef →
        Matrix.kronecker (CFC.rpow A (p : ℝ)) (CFC.rpow B (1 - (p : ℝ))) =
          ∫ r in Set.Ioi 0, (r ^ ((p : ℝ) - 1)) •
            Matrix.andoResolventIntegrand (a := a) (b := b) r A B ∂μ) := by
  obtain ⟨μ, hint, hpow⟩ := audenaertRpowIntegralRepresentation (a := a × b) hp
  refine ⟨μ, ?_, ?_⟩
  · intro A B hA hB
    let C : CMatrix (a × b) := Matrix.kronecker A B⁻¹
    let Y : CMatrix (a × b) := Matrix.kronecker (1 : CMatrix a) B
    have hpReal : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      exact ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
    have hCpsd : C.PosSemidef := by
      simpa [C] using hA.kronecker hB.inv.posSemidef
    have hAudInt :
        IntegrableOn (fun r : ℝ => audenaertRpowIntegrand (p : ℝ) r C)
          (Set.Ioi 0) μ :=
      hint hCpsd
    have hAudRightInt :
        IntegrableOn (fun r : ℝ => audenaertRpowIntegrand (p : ℝ) r C * Y)
          (Set.Ioi 0) μ :=
      cMatrix_integrableOn_mul_right hAudInt Y
    let F : ℝ → CMatrix (a × b) := fun r =>
      audenaertRpowIntegrand (p : ℝ) r C * Y
    let G : ℝ → CMatrix (a × b) := fun r =>
      (r ^ ((p : ℝ) - 1)) •
        Matrix.andoResolventIntegrand (a := a) (b := b) r A B
    have hEqOn : Set.EqOn F G (Set.Ioi 0) := by
      intro r hr
      simpa [F, G, C, Y] using
        audenaertRpowIntegrand_kronecker_inv_mul_right_eq_ando
          (a := a) (b := b) (p := (p : ℝ)) (r := r) (A := A) (B := B)
          hpReal hr hA hB
    have hGInt : IntegrableOn G (Set.Ioi 0) μ :=
      hAudRightInt.congr_fun hEqOn measurableSet_Ioi
    simpa [G] using hGInt
  · intro A B hA hB
    let C : CMatrix (a × b) := Matrix.kronecker A B⁻¹
    let Y : CMatrix (a × b) := Matrix.kronecker (1 : CMatrix a) B
    have hpReal : (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
      exact ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
    have hp0 : 0 ≤ (p : ℝ) := by
      exact_mod_cast (show (0 : ℝ≥0) ≤ p from zero_le)
    have hCpsd : C.PosSemidef := by
      simpa [C] using hA.kronecker hB.inv.posSemidef
    have hAudInt :
        IntegrableOn (fun r : ℝ => audenaertRpowIntegrand (p : ℝ) r C)
          (Set.Ioi 0) μ :=
      hint hCpsd
    let F : ℝ → CMatrix (a × b) := fun r =>
      audenaertRpowIntegrand (p : ℝ) r C * Y
    let G : ℝ → CMatrix (a × b) := fun r =>
      (r ^ ((p : ℝ) - 1)) •
        Matrix.andoResolventIntegrand (a := a) (b := b) r A B
    have hEqOn : Set.EqOn F G (Set.Ioi 0) := by
      intro r hr
      simpa [F, G, C, Y] using
        audenaertRpowIntegrand_kronecker_inv_mul_right_eq_ando
          (a := a) (b := b) (p := (p : ℝ)) (r := r) (A := A) (B := B)
          hpReal hr hA hB
    have hCpow := hpow hCpsd
    have hLeft : CFC.rpow C (p : ℝ) * Y = ∫ r in Set.Ioi 0, F r ∂μ := by
      calc
        CFC.rpow C (p : ℝ) * Y =
            (∫ r in Set.Ioi 0, audenaertRpowIntegrand (p : ℝ) r C ∂μ) * Y := by
          rw [hCpow]
        _ = ∫ r in Set.Ioi 0, audenaertRpowIntegrand (p : ℝ) r C * Y ∂μ := by
          rw [cMatrix_setIntegral_mul_right hAudInt Y]
        _ = ∫ r in Set.Ioi 0, F r ∂μ := by
          rfl
    have hFGint : ∫ r in Set.Ioi 0, F r ∂μ = ∫ r in Set.Ioi 0, G r ∂μ := by
      apply MeasureTheory.integral_congr_ae
      exact ae_restrict_of_forall_mem measurableSet_Ioi hEqOn
    have hTensor :
        CFC.rpow C (p : ℝ) * Y =
          Matrix.kronecker (CFC.rpow A (p : ℝ)) (CFC.rpow B (1 - (p : ℝ))) := by
      simpa [C, Y] using
        cMatrix_rpow_kronecker_inv_mul_right_eq_tensor_one_sub
          (a := a) (b := b) (A := A) (B := B) hA hB hp0
    calc
      Matrix.kronecker (CFC.rpow A (p : ℝ)) (CFC.rpow B (1 - (p : ℝ))) =
          CFC.rpow C (p : ℝ) * Y := by
        exact hTensor.symm
      _ = ∫ r in Set.Ioi 0, F r ∂μ := hLeft
      _ = ∫ r in Set.Ioi 0, G r ∂μ := hFGint
      _ = ∫ r in Set.Ioi 0, (r ^ ((p : ℝ) - 1)) •
          Matrix.andoResolventIntegrand (a := a) (b := b) r A B ∂μ := by
        rfl
