-- Prove2me | solution 1 for QIT.posSemidef_trace_mul_le_psdSchattenPNorm_of_tracePower_le_one
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:43:08.954344+00:00
-- url     : https://prove2.me/submissions/2477a30a-a008-4b76-801f-81cceace41c1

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
import Theorems.hex_af.hex_57.Thm_QIT_cMatrix_rpow_unitary_conj
import Theorems.hex_61.hex_76.Thm_QIT_posSemidef_sum_diagonal_re_rpow_le_psdTracePower
import Theorems.hex_88.hex_57.Thm_QIT_posSemidef_trace_mul_eq_eigenvalue_conjugate_diag_sum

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









/-- PSD power traces are invariant under unitary conjugation. -/
theorem psdTracePower_unitary_conj
    (U : Matrix.unitaryGroup a ℂ) {A : CMatrix a} (hA : A.PosSemidef)
    {p : ℝ} (hp : 0 ≤ p) :
    psdTracePower (star (U : CMatrix a) * A * (U : CMatrix a))
      (posSemidef_unitary_conj hA U) p =
      psdTracePower A hA p := by
  rw [psdTracePower, psdTracePower, cMatrix_rpow_unitary_conj hA U hp]
  rw [Matrix.trace_mul_cycle]
  simp






























































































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
    {M B : CMatrix a} (hM : M.PosSemidef) (hB : B.PosSemidef)
    {p q : ℝ} (hpq : p.HolderConjugate q) (hq : 1 ≤ q)
    (hBq : psdTracePower B hB q ≤ 1) :
    ((M * B).trace).re ≤ psdSchattenPNorm M hM ⟨p, hpq.pos⟩ := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hM.isHermitian.eigenvectorUnitary
  let B' : CMatrix a := star (U : CMatrix a) * B * (U : CMatrix a)
  have hB' : B'.PosSemidef := by
    simpa [B'] using posSemidef_unitary_conj hB U
  have htrace :
      ((M * B).trace).re =
        ∑ i ∈ (Finset.univ : Finset a),
          hM.isHermitian.eigenvalues i * (B' i i).re := by
    simpa [U, B'] using
      posSemidef_trace_mul_eq_eigenvalue_conjugate_diag_sum (M := M) (B := B) hM
  have hholder :
      ∑ i ∈ (Finset.univ : Finset a),
          hM.isHermitian.eigenvalues i * (B' i i).re ≤
        (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i ^ p) ^ (1 / p) *
          (∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q) ^ (1 / q) :=
    Real.inner_le_Lp_mul_Lq_of_nonneg
      (s := (Finset.univ : Finset a))
      (f := fun i => hM.isHermitian.eigenvalues i)
      (g := fun i => (B' i i).re)
      hpq
      (fun i _ => hM.eigenvalues_nonneg i)
      (fun i _ => posSemidef_diagonal_re_nonneg hB' i)
  have hMnorm :
      (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i ^ p) ^ (1 / p) =
        psdSchattenPNorm M hM ⟨p, hpq.pos⟩ := by
    rw [psdSchattenPNorm, Internal.psdSchattenExpression,
      psdTracePower_eq_sum_eigenvalues_rpow]
    simp
  have hBpower_conj :
      psdTracePower B' hB' q = psdTracePower B hB q := by
    dsimp [B']
    exact psdTracePower_unitary_conj U hB (p := q) (le_of_lt hpq.symm.pos)
  have hBdiag_sum_le_one :
      ∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q ≤ 1 := by
    have hdiag_le := posSemidef_sum_diagonal_re_rpow_le_psdTracePower hB' hq
    have hpower_le : psdTracePower B' hB' q ≤ 1 := by
      rw [hBpower_conj]
      exact hBq
    have hdiag_le' :
        ∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q ≤ psdTracePower B' hB' q := by
      simpa using hdiag_le
    exact hdiag_le'.trans hpower_le
  have hBdiag_sum_nonneg :
      0 ≤ ∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q := by
    exact Finset.sum_nonneg fun i _ =>
      Real.rpow_nonneg (posSemidef_diagonal_re_nonneg hB' i) q
  have hBnorm_le :
      (∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q) ^ (1 / q) ≤ 1 :=
    Real.rpow_le_one hBdiag_sum_nonneg hBdiag_sum_le_one hpq.symm.one_div_nonneg
  calc
    ((M * B).trace).re =
        ∑ i ∈ (Finset.univ : Finset a),
          hM.isHermitian.eigenvalues i * (B' i i).re := htrace
    _ ≤ (∑ i ∈ (Finset.univ : Finset a), hM.isHermitian.eigenvalues i ^ p) ^ (1 / p) *
          (∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q) ^ (1 / q) := hholder
    _ = psdSchattenPNorm M hM ⟨p, hpq.pos⟩ *
          (∑ i ∈ (Finset.univ : Finset a), (B' i i).re ^ q) ^ (1 / q) := by
            rw [hMnorm]
    _ ≤ psdSchattenPNorm M hM ⟨p, hpq.pos⟩ * 1 :=
          mul_le_mul_of_nonneg_left hBnorm_le
            (psdSchattenPNorm_nonneg M hM ⟨p, hpq.pos⟩)
    _ = psdSchattenPNorm M hM ⟨p, hpq.pos⟩ := by rw [mul_one]
