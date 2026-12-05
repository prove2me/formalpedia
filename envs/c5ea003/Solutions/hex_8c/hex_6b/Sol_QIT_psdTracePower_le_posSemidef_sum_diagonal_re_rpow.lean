-- Prove2me | solution 1 for QIT.psdTracePower_le_posSemidef_sum_diagonal_re_rpow
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:42:54.875995+00:00
-- url     : https://prove2.me/submissions/5c0cfdc1-e33e-4881-ad18-092e44bf5303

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
import Theorems.hex_2d.hex_e8.Thm_QIT_eigenvalue_weighted_rpow_le_posSemidef_diagonal_re_rpow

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

theorem solution
    {B : CMatrix a} (hB : B.PosSemidef) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    psdTracePower B hB p ≤ ∑ i, (B i i).re ^ p := by
  classical
  have hpoint :
      ∀ i, (∑ j,
        Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
          hB.isHermitian.eigenvalues j ^ p) ≤ (B i i).re ^ p :=
    fun i => eigenvalue_weighted_rpow_le_posSemidef_diagonal_re_rpow hB hp0 hp1 i
  have hdouble :
      (∑ i, ∑ j,
          Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
            hB.isHermitian.eigenvalues j ^ p) =
        ∑ j, hB.isHermitian.eigenvalues j ^ p := by
    calc
      (∑ i, ∑ j,
          Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
            hB.isHermitian.eigenvalues j ^ p)
          = ∑ j, ∑ i,
              Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
                hB.isHermitian.eigenvalues j ^ p := by
              rw [Finset.sum_comm]
      _ = ∑ j,
              (∑ i, Complex.normSq
                ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j)) *
                hB.isHermitian.eigenvalues j ^ p := by
              simp [Finset.sum_mul]
      _ = ∑ j, hB.isHermitian.eigenvalues j ^ p := by
              simp_rw [unitary_col_normSq_sum hB.isHermitian.eigenvectorUnitary]
              simp
  rw [psdTracePower_eq_sum_eigenvalues_rpow]
  rw [← hdouble]
  exact Finset.sum_le_sum fun i _ => hpoint i
