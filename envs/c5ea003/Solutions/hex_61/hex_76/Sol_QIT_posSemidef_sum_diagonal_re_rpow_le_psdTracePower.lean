-- Prove2me | solution 1 for QIT.posSemidef_sum_diagonal_re_rpow_le_psdTracePower
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:42:32.70868+00:00
-- url     : https://prove2.me/submissions/f18c0024-1b90-411d-9111-27dbd5271374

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
import Theorems.hex_6b.hex_4a.Thm_QIT_posSemidef_diagonal_re_rpow_le_eigenvalue_weighted_rpow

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
    {B : CMatrix a} (hB : B.PosSemidef) {q : ℝ} (hq : 1 ≤ q) :
    (∑ i, (B i i).re ^ q) ≤ psdTracePower B hB q := by
  classical
  have hpoint :
      ∀ i, (B i i).re ^ q ≤
        ∑ j, Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
          hB.isHermitian.eigenvalues j ^ q :=
    fun i => posSemidef_diagonal_re_rpow_le_eigenvalue_weighted_rpow hB hq i
  have hsum_le :
      (∑ i, (B i i).re ^ q) ≤
        ∑ i, ∑ j,
          Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
            hB.isHermitian.eigenvalues j ^ q :=
    Finset.sum_le_sum fun i _ => hpoint i
  have hdouble :
      (∑ i, ∑ j,
          Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
            hB.isHermitian.eigenvalues j ^ q) =
        ∑ j, hB.isHermitian.eigenvalues j ^ q := by
    calc
      (∑ i, ∑ j,
          Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
            hB.isHermitian.eigenvalues j ^ q)
          = ∑ j, ∑ i,
              Complex.normSq ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j) *
                hB.isHermitian.eigenvalues j ^ q := by
              rw [Finset.sum_comm]
      _ = ∑ j,
              (∑ i, Complex.normSq
                ((hB.isHermitian.eigenvectorUnitary : CMatrix a) i j)) *
                hB.isHermitian.eigenvalues j ^ q := by
              simp [Finset.sum_mul]
      _ = ∑ j, hB.isHermitian.eigenvalues j ^ q := by
              simp_rw [unitary_col_normSq_sum hB.isHermitian.eigenvectorUnitary]
              simp
  rw [psdTracePower_eq_sum_eigenvalues_rpow]
  exact hsum_le.trans_eq hdouble
