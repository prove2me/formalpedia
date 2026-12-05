-- Prove2me | solution 1 for QIT.psdTraceHolderUnitBall_isGreatest
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:44:04.130296+00:00
-- url     : https://prove2.me/submissions/3a18ea8e-50fa-4761-bb70-c19f51a285d6

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fintype.Basic
import Theorems.hex_f1.hex_7b.Thm_QIT_cMatrix_rpow_diagonal_ofReal
import Theorems.hex_af.hex_57.Thm_QIT_cMatrix_rpow_unitary_conj
import Theorems.hex_88.hex_57.Thm_QIT_posSemidef_trace_mul_eq_eigenvalue_conjugate_diag_sum
import Theorems.hex_66.hex_74.Thm_QIT_posSemidef_trace_mul_le_psdSchattenPNorm_of_tracePower_le_one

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















/-- PSD power traces unfold to the sum of eigenvalue powers. -/
theorem psdTracePower_eq_sum_eigenvalues_rpow
    (A : CMatrix a) (hA : A.PosSemidef) (p : ℝ) :
    psdTracePower A hA p = ∑ i, hA.isHermitian.eigenvalues i ^ p := by
  rw [psdTracePower]
  change (Matrix.trace (A ^ p)).re = ∑ i, hA.isHermitian.eigenvalues i ^ p
  rw [CFC.rpow_eq_cfc_real (a := A) (y := p)
    (ha := Matrix.nonneg_iff_posSemidef.mpr hA)]
  rw [hA.isHermitian.cfc_eq]
  simp only [Matrix.IsHermitian.cfc]
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal]
  simp [Function.comp_apply]





section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity











/-- PSD power traces of nonnegative real diagonal matrices are entrywise
power sums. -/
theorem psdTracePower_diagonal_ofReal
    (d : a → ℝ) (hd : ∀ i, 0 ≤ d i) (p : ℝ) :
    psdTracePower (Matrix.diagonal fun i => (d i : ℂ) : CMatrix a)
      (Matrix.PosSemidef.diagonal (d := fun i => (d i : ℂ)) (by
        intro i
        change (0 : ℂ) ≤ (d i : ℂ)
        exact_mod_cast hd i)) p =
      ∑ i, d i ^ p := by
  rw [psdTracePower, cMatrix_rpow_diagonal_ofReal d hd p, Matrix.trace_diagonal]
  simp




























































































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
# Finite-dimensional Schatten `p`-norm kernels

This module introduces the PSD matrix power-trace expression, the associated
spectral Schatten `p`-norm expression, and the finite-dimensional PSD trace
Holder upper bounds used by the one-shot Renyi proof route.

The reverse-Holder and support-domination side of the route is handled by
separate negative-power infrastructure.
-/



open scoped ComplexOrder MatrixOrder NNReal

open Matrix Polynomial

open QIT

universe u v



variable {a : Type u} [Fintype a] [DecidableEq a]























namespace QIT.Matrix

























variable {r : Type v} [Fintype r] [DecidableEq r]











end QIT.Matrix








































































namespace QIT.State

variable {b : Type v} [Fintype b] [DecidableEq b]





end QIT.State





















section RpowContinuity

open scoped Matrix.Norms.L2Operator



























end RpowContinuity








































































































namespace QIT.SchattenOrder



















end QIT.SchattenOrder

theorem solution
    {M : CMatrix a} (hM : M.PosSemidef) {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    IsGreatest (psdTraceHolderUnitBallValueSet M q)
      (psdSchattenPNorm M hM ⟨p, hpq.pos⟩) := by
  classical
  constructor
  · let U : Matrix.unitaryGroup a ℂ := hM.isHermitian.eigenvectorUnitary
    let f : a → ℝ≥0 := fun i => ⟨hM.isHermitian.eigenvalues i, hM.eigenvalues_nonneg i⟩
    rcases (NNReal.isGreatest_Lp (s := (Finset.univ : Finset a)) f hpq).1 with
      ⟨g, hg, hval⟩
    let d : a → ℝ := fun i => (g i : ℝ)
    let D : CMatrix a := Matrix.diagonal fun i => (d i : ℂ)
    have hd : ∀ i, 0 ≤ d i := fun i => (g i).2
    have hD : D.PosSemidef := by
      dsimp [D, d]
      exact Matrix.PosSemidef.diagonal (d := fun i => ((g i : ℝ) : ℂ)) (by
        intro i
        change (0 : ℂ) ≤ ((g i : ℝ) : ℂ)
        exact_mod_cast (g i).2)
    let B : CMatrix a := (U : CMatrix a) * D * star (U : CMatrix a)
    have hB : B.PosSemidef := by
      simpa [B] using hD.mul_mul_conjTranspose_same (U : CMatrix a)
    have hUBU : star (U : CMatrix a) * B * (U : CMatrix a) = D := by
      have hUU : star (U : CMatrix a) * (U : CMatrix a) = 1 :=
        Unitary.coe_star_mul_self U
      calc
        star (U : CMatrix a) * B * (U : CMatrix a)
            = (star (U : CMatrix a) * (U : CMatrix a)) * D *
                (star (U : CMatrix a) * (U : CMatrix a)) := by
                dsimp [B]
                noncomm_ring
        _ = D := by simp [hUU]
    have hBpower_eq_Dpower :
        psdTracePower B hB q = psdTracePower D hD q := by
      rw [psdTracePower, psdTracePower]
      have htrace :
          (CFC.rpow D q).trace.re = (CFC.rpow B q).trace.re := by
        rw [← hUBU]
        rw [cMatrix_rpow_unitary_conj hB U (le_of_lt hpq.symm.pos)]
        rw [Matrix.trace_mul_cycle]
        simp
      exact htrace.symm
    have hDpower :
        psdTracePower D hD q = ∑ i, d i ^ q := by
      dsimp [D]
      simpa [d] using psdTracePower_diagonal_ofReal (a := a) d hd q
    have hgNN : ∑ i ∈ (Finset.univ : Finset a), g i ^ q ≤ 1 := by
      simpa using hg
    have hgR : (∑ i ∈ (Finset.univ : Finset a), d i ^ q) ≤ 1 := by
      have hgR0 :
          ((∑ i ∈ (Finset.univ : Finset a), g i ^ q : ℝ≥0) : ℝ) ≤ (1 : ℝ) := by
        exact_mod_cast hgNN
      simpa [d] using hgR0
    have hBq : psdTracePower B hB q ≤ 1 := by
      rw [hBpower_eq_Dpower, hDpower]
      simpa using hgR
    have htraceB :
        ((M * B).trace).re = ∑ i ∈ (Finset.univ : Finset a),
          hM.isHermitian.eigenvalues i * d i := by
      rw [posSemidef_trace_mul_eq_eigenvalue_conjugate_diag_sum
        (M := M) (B := B) hM]
      change (∑ i, hM.isHermitian.eigenvalues i *
          ((star (U : CMatrix a) * B * (U : CMatrix a)) i i).re) =
        ∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i * d i
      rw [hUBU]
      simp [D]
    have hvalR :
        (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i * d i) =
          psdSchattenPNorm M hM ⟨p, hpq.pos⟩ := by
      have hval_coe := congrArg (fun x : ℝ≥0 => (x : ℝ)) hval
      have hvalR0 :
          (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i * d i) =
            (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i ^ p) ^ (1 / p) := by
        simpa [f, d] using hval_coe
      calc
        (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i * d i)
            = (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i ^ p) ^
                (1 / p) := hvalR0
        _ = psdSchattenPNorm M hM ⟨p, hpq.pos⟩ := by
            rw [psdSchattenPNorm, Internal.psdSchattenExpression,
              psdTracePower_eq_sum_eigenvalues_rpow]
            simp
    refine ⟨B, hB, hBq, ?_⟩
    rw [htraceB, hvalR]
  · intro x hx
    rcases hx with ⟨B, hB, hBq, rfl⟩
    exact posSemidef_trace_mul_le_psdSchattenPNorm_of_tracePower_le_one
      (M := M) (B := B) hM hB hpq (le_of_lt hpq.symm.lt) hBq
