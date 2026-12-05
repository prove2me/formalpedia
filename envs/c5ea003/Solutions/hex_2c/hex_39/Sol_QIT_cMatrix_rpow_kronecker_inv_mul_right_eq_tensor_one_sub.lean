-- Prove2me | solution 1 for QIT.cMatrix_rpow_kronecker_inv_mul_right_eq_tensor_one_sub
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:38:14.801764+00:00
-- url     : https://prove2.me/submissions/e24dc558-6488-4b60-8a33-6e916c852d36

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
import Theorems.hex_8e.hex_e4.Thm_QIT_cMatrix_rpow_conjStarAlgAut_nonneg
import Theorems.hex_f1.hex_7b.Thm_QIT_cMatrix_rpow_diagonal_ofReal
import Theorems.hex_8a.hex_81.Thm_QIT_cMatrix_rpow_nonsing_inv_eq_rpow_neg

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
    {A : CMatrix a} {B : CMatrix b}
    (hA : A.PosSemidef) (hB : B.PosDef)
    {p : ℝ} (hp0 : 0 ≤ p) :
    CFC.rpow (Matrix.kronecker A B⁻¹) p *
        Matrix.kronecker (1 : CMatrix a) B =
      Matrix.kronecker (CFC.rpow A p) (CFC.rpow B (1 - p)) := by
  have hBinv_psd : B⁻¹.PosSemidef := hB.inv.posSemidef
  have hpowK :
      CFC.rpow (Matrix.kronecker A B⁻¹) p =
        Matrix.kronecker (CFC.rpow A p) (CFC.rpow B⁻¹ p) := by
    simpa using
      cMatrix_rpow_kronecker_nonneg
        (A := A) (B := B⁻¹) hA hBinv_psd hp0
  have hBpow : CFC.rpow B⁻¹ p * B = CFC.rpow B (1 - p) := by
    rw [cMatrix_rpow_nonsing_inv_eq_rpow_neg hB p]
    have hBpowone : CFC.rpow B (1 : ℝ) = B :=
      CFC.rpow_one B (ha := Matrix.nonneg_iff_posSemidef.mpr hB.posSemidef)
    calc
      CFC.rpow B (-p) * B =
          CFC.rpow B (-p) * CFC.rpow B (1 : ℝ) := by
        rw [hBpowone]
      _ = CFC.rpow B (-p + 1) := by
        exact (CFC.rpow_add (a := B) (x := -p) (y := 1) hB.isUnit).symm
      _ = CFC.rpow B (1 - p) := by
        ring_nf
  calc
    CFC.rpow (Matrix.kronecker A B⁻¹) p *
        Matrix.kronecker (1 : CMatrix a) B =
      Matrix.kronecker (CFC.rpow A p) (CFC.rpow B⁻¹ p) *
        Matrix.kronecker (1 : CMatrix a) B := by
        rw [hpowK]
    _ =
      Matrix.kronecker (CFC.rpow A p * (1 : CMatrix a))
        (CFC.rpow B⁻¹ p * B) := by
        simpa [Matrix.kronecker] using
          (Matrix.mul_kronecker_mul
            (CFC.rpow A p) (1 : CMatrix a) (CFC.rpow B⁻¹ p) B).symm
    _ = Matrix.kronecker (CFC.rpow A p) (CFC.rpow B (1 - p)) := by
        rw [hBpow]
        simp
