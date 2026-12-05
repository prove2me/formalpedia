-- Prove2me | solution 1 for QIT.State.sandwichedRenyiQ_kronecker
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:38:14.548155+00:00
-- url     : https://prove2.me/submissions/6f11364e-519f-4549-a725-e9a721ae3363

import Definitions.hex_b8.hex_cd.Def_QIT_Information_Renyi_Renyi
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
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
import Theorems.hex_8e.hex_e4.Thm_QIT_cMatrix_rpow_conjStarAlgAut_nonneg
import Theorems.hex_f1.hex_7b.Thm_QIT_cMatrix_rpow_diagonal_ofReal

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







private theorem cMatrix_rpow_kronecker_nonneg_core
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {A : CMatrix a} {B : CMatrix b} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {s : ℝ} (hs0 : 0 ≤ s) :
    CFC.rpow (Matrix.kronecker A B) s =
      Matrix.kronecker (CFC.rpow A s) (CFC.rpow B s) := by
  let UA := hA.isHermitian.eigenvectorUnitary
  let UB := hB.isHermitian.eigenvectorUnitary
  let U : Matrix.unitaryGroup (Prod a b) ℂ :=
    ⟨Matrix.kronecker (UA : CMatrix a) (UB : CMatrix b),
      Matrix.kronecker_mem_unitary UA.2 UB.2⟩
  let da : a -> ℝ := hA.isHermitian.eigenvalues
  let db : b -> ℝ := hB.isHermitian.eigenvalues
  let dprod : Prod a b -> ℝ := fun i => da i.1 * db i.2
  have hda : ∀ i, 0 ≤ da i := fun i => hA.eigenvalues_nonneg i
  have hdb : ∀ i, 0 ≤ db i := fun i => hB.eigenvalues_nonneg i
  have hdprod : ∀ i, 0 ≤ dprod i := fun i => mul_nonneg (hda i.1) (hdb i.2)
  have hA_spec :
      A = Unitary.conjStarAlgAut ℂ _ UA
        (Matrix.diagonal (fun i => (da i : ℂ))) := by
    simpa [UA, da, Function.comp_def] using hA.isHermitian.spectral_theorem
  have hB_spec :
      B = Unitary.conjStarAlgAut ℂ _ UB
        (Matrix.diagonal (fun i => (db i : ℂ))) := by
    simpa [UB, db, Function.comp_def] using hB.isHermitian.spectral_theorem
  have hAB_spec :
      Matrix.kronecker A B =
        Unitary.conjStarAlgAut ℂ _ U
          (Matrix.diagonal (fun i => (dprod i : ℂ))) := by
    rw [hA_spec, hB_spec]
    simp [U, dprod, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul,
      Matrix.diagonal_kronecker_diagonal, Matrix.mul_assoc]
  have hDprod_psd :
      (Matrix.diagonal (fun i => (dprod i : ℂ)) : CMatrix (Prod a b)).PosSemidef :=
    Matrix.PosSemidef.diagonal (d := fun i => (dprod i : ℂ)) (by
      intro i
      change (0 : ℂ) ≤ (dprod i : ℂ)
      exact_mod_cast hdprod i)
  have hA_rpow :
      CFC.rpow A s =
        Unitary.conjStarAlgAut ℂ _ UA
          (Matrix.diagonal (fun i => ((da i ^ s : ℝ) : ℂ))) := by
    rw [hA_spec]
    rw [cMatrix_rpow_conjStarAlgAut_nonneg UA
      (Matrix.PosSemidef.diagonal (d := fun i => (da i : ℂ)) (by
        intro i
        change (0 : ℂ) ≤ (da i : ℂ)
        exact_mod_cast hda i)) hs0]
    rw [cMatrix_rpow_diagonal_ofReal da hda s]
  have hB_rpow :
      CFC.rpow B s =
        Unitary.conjStarAlgAut ℂ _ UB
          (Matrix.diagonal (fun i => ((db i ^ s : ℝ) : ℂ))) := by
    rw [hB_spec]
    rw [cMatrix_rpow_conjStarAlgAut_nonneg UB
      (Matrix.PosSemidef.diagonal (d := fun i => (db i : ℂ)) (by
        intro i
        change (0 : ℂ) ≤ (db i : ℂ)
        exact_mod_cast hdb i)) hs0]
    rw [cMatrix_rpow_diagonal_ofReal db hdb s]
  have hleft :
      CFC.rpow (Matrix.kronecker A B) s =
        Unitary.conjStarAlgAut ℂ _ U
          (Matrix.diagonal (fun i => ((dprod i ^ s : ℝ) : ℂ))) := by
    rw [hAB_spec]
    rw [cMatrix_rpow_conjStarAlgAut_nonneg U hDprod_psd hs0]
    rw [cMatrix_rpow_diagonal_ofReal dprod hdprod s]
  have hdiag :
      Matrix.diagonal (fun i : Prod a b => ((dprod i ^ s : ℝ) : ℂ)) =
        Matrix.diagonal (fun i : Prod a b =>
          (((da i.1 ^ s) * (db i.2 ^ s) : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [dprod, Real.mul_rpow (hda i.1) (hdb i.2)]
    · simp [Matrix.diagonal, hij]
  have hright :
      Matrix.kronecker (CFC.rpow A s) (CFC.rpow B s) =
        Unitary.conjStarAlgAut ℂ _ U
          (Matrix.diagonal (fun i : Prod a b =>
            (((da i.1 ^ s) * (db i.2 ^ s) : ℝ) : ℂ))) := by
    rw [hA_rpow, hB_rpow]
    simp [U, Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul,
      Matrix.diagonal_kronecker_diagonal, Matrix.mul_assoc]
  rw [hleft, hdiag, hright]

/-- Kronecker products commute with `CFC.rpow` for positive semidefinite
matrices and nonnegative exponents. -/
theorem cMatrix_rpow_kronecker_nonneg
    {a : Type u} {b : Type v} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {A : CMatrix a} {B : CMatrix b} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {s : ℝ} (hs0 : 0 ≤ s) :
    CFC.rpow (Matrix.kronecker A B) s =
      Matrix.kronecker (CFC.rpow A s) (CFC.rpow B s) :=
  cMatrix_rpow_kronecker_nonneg_core hA hB hs0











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

open QIT

universe u v



variable {a b : Type u} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

















namespace QIT.Classical



end QIT.Classical

open QIT
open QIT.State

theorem solution
    {b : Type v} [Fintype b] [DecidableEq b]
    {ρ₁ σ₁ : CMatrix a} {ρ₂ σ₂ : CMatrix b}
    (hρ₁ : ρ₁.PosSemidef) (hσ₁ : σ₁.PosSemidef)
    (hρ₂ : ρ₂.PosSemidef) (hσ₂ : σ₂.PosSemidef)
    (α : ℝ) (hs_nonneg : 0 ≤ (1 - α) / (2 * α)) (hα_nonneg : 0 ≤ α) :
    sandwichedRenyiQ
        (Matrix.kronecker ρ₁ ρ₂)
        (Matrix.kronecker σ₁ σ₂)
        (hρ₁.kronecker hρ₂) (hσ₁.kronecker hσ₂) α =
      sandwichedRenyiQ ρ₁ σ₁ hρ₁ hσ₁ α *
        sandwichedRenyiQ ρ₂ σ₂ hρ₂ hσ₂ α := by
  let s : ℝ := (1 - α) / (2 * α)
  let C₁ : CMatrix a := CFC.rpow σ₁ s
  let C₂ : CMatrix b := CFC.rpow σ₂ s
  let inner₁ : CMatrix a := C₁ * ρ₁ * C₁
  let inner₂ : CMatrix b := C₂ * ρ₂ * C₂
  have hC :
      CFC.rpow (Matrix.kronecker σ₁ σ₂) s =
        Matrix.kronecker C₁ C₂ := by
    simpa [C₁, C₂, s] using cMatrix_rpow_kronecker_nonneg hσ₁ hσ₂ hs_nonneg
  have hinner :
      CFC.rpow (Matrix.kronecker σ₁ σ₂) s *
          Matrix.kronecker ρ₁ ρ₂ *
          CFC.rpow (Matrix.kronecker σ₁ σ₂) s =
        Matrix.kronecker inner₁ inner₂ := by
    rw [hC]
    simp [inner₁, inner₂, Matrix.mul_kronecker_mul, Matrix.mul_assoc]
  have hC₁_hm : C₁.IsHermitian :=
    (QIT.renyi_cMatrix_rpow_posSemidef σ₁ s).isHermitian
  have hC₂_hm : C₂.IsHermitian :=
    (QIT.renyi_cMatrix_rpow_posSemidef σ₂ s).isHermitian
  have hinner₁_psd : inner₁.PosSemidef := by
    have h := Matrix.PosSemidef.conjTranspose_mul_mul_same hρ₁ C₁
    rwa [hC₁_hm.eq] at h
  have hinner₂_psd : inner₂.PosSemidef := by
    have h := Matrix.PosSemidef.conjTranspose_mul_mul_same hρ₂ C₂
    rwa [hC₂_hm.eq] at h
  have htraceC :
      (CFC.rpow
        (CFC.rpow (Matrix.kronecker σ₁ σ₂) s * Matrix.kronecker ρ₁ ρ₂ *
          CFC.rpow (Matrix.kronecker σ₁ σ₂) s) α).trace =
        (CFC.rpow inner₁ α).trace * (CFC.rpow inner₂ α).trace := by
    rw [hinner]
    rw [cMatrix_rpow_kronecker_nonneg hinner₁_psd hinner₂_psd hα_nonneg]
    change
      (Matrix.kroneckerMap (fun x y => x * y)
        (CFC.rpow inner₁ α) (CFC.rpow inner₂ α)).trace =
        (CFC.rpow inner₁ α).trace * (CFC.rpow inner₂ α).trace
    rw [Matrix.trace_kronecker]
  have h_im1 : ((CFC.rpow inner₁ α).trace).im = 0 := by
    have htrace_nonneg : 0 ≤ (CFC.rpow inner₁ α).trace :=
      Matrix.PosSemidef.trace_nonneg
        (Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := inner₁) (y := α)))
    exact htrace_nonneg.2.symm
  have h_im2 : ((CFC.rpow inner₂ α).trace).im = 0 := by
    have htrace_nonneg : 0 ≤ (CFC.rpow inner₂ α).trace :=
      Matrix.PosSemidef.trace_nonneg
        (Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := inner₂) (y := α)))
    exact htrace_nonneg.2.symm
  unfold sandwichedRenyiQ
  change
    (CFC.rpow
      (CFC.rpow (Matrix.kronecker σ₁ σ₂) s * Matrix.kronecker ρ₁ ρ₂ *
        CFC.rpow (Matrix.kronecker σ₁ σ₂) s) α).trace.re =
      (CFC.rpow inner₁ α).trace.re * (CFC.rpow inner₂ α).trace.re
  rw [htraceC, Complex.mul_re, h_im1, h_im2]
  ring
