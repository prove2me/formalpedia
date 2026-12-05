-- Prove2me | solution 1 for QIT.cMatrix_rpow_psdSupportCompress_reconstruct_self
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:38:29.629124+00:00
-- url     : https://prove2.me/submissions/a575e7b9-4d88-4324-afc6-be56b450cf25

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













































/-- Real powers of a PSD matrix are diagonalized by the same eigenbasis, with
entrywise real powers of the eigenvalues. -/
theorem cMatrix_rpow_eq_eigenbasis_diagonal
    {A : CMatrix a} (hA : A.PosSemidef) (s : ℝ) :
    CFC.rpow A s =
      (hA.isHermitian.eigenvectorUnitary : CMatrix a) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) *
          star (hA.isHermitian.eigenvectorUnitary : CMatrix a) := by
  change A ^ s =
      (hA.isHermitian.eigenvectorUnitary : CMatrix a) *
        Matrix.diagonal (fun i => ((hA.isHermitian.eigenvalues i ^ s : ℝ) : ℂ)) *
          star (hA.isHermitian.eigenvectorUnitary : CMatrix a)
  rw [CFC.rpow_eq_cfc_real (a := A) (y := s)
    (ha := Matrix.nonneg_iff_posSemidef.mpr hA)]
  rw [hA.isHermitian.cfc_eq]
  simp [Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Function.comp_def]


























namespace State

variable {b : Type v} [Fintype b] [DecidableEq b]





end State





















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
    (N : CMatrix a) (hN : N.PosSemidef) {s : ℝ} (hs : s ≠ 0) :
    let V : Matrix a (psdSupportIndex N hN) ℂ := psdSupportIsometry N hN
    V * CFC.rpow (psdSupportCompress N hN N) s * Matrix.conjTranspose V =
      CFC.rpow N s := by
  classical
  dsimp
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let d : a → ℝ := fun i => hN.isHermitian.eigenvalues i
  have hcomp :
      psdSupportCompress N hN N =
        (Matrix.diagonal fun i : psdSupportIndex N hN =>
          ((d i.1 : ℝ) : ℂ)) := by
    simpa [d] using psdSupportCompress_self_eq_diagonal N hN
  have hcomp_pow :
      CFC.rpow (psdSupportCompress N hN N) s =
        (Matrix.diagonal fun i : psdSupportIndex N hN =>
          ((d i.1 ^ s : ℝ) : ℂ)) := by
    rw [hcomp]
    exact cMatrix_rpow_diagonal_ofReal
      (fun i : psdSupportIndex N hN => d i.1)
      (fun i => le_of_lt i.2) s
  have hNpow :
      CFC.rpow N s =
        (U : CMatrix a) *
          Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ)) *
            star (U : CMatrix a) := by
    simpa [U, d] using cMatrix_rpow_eq_eigenbasis_diagonal hN s
  rw [show N ^ s =
        (U : CMatrix a) *
          Matrix.diagonal (fun i => ((d i ^ s : ℝ) : ℂ)) *
            star (U : CMatrix a) from hNpow,
      show (psdSupportCompress N hN N) ^ s =
        (Matrix.diagonal fun i : psdSupportIndex N hN =>
          ((d i.1 ^ s : ℝ) : ℂ)) from hcomp_pow]
  ext i j
  let f : a → ℂ := fun x =>
    (U : CMatrix a) i x * ((d x ^ s : ℝ) : ℂ) *
      star ((U : CMatrix a) j x)
  have hsub :
      (∑ x : psdSupportIndex N hN,
          (U : CMatrix a) i x.1 * ((d x.1 ^ s : ℝ) : ℂ) *
            star ((U : CMatrix a) j x.1)) =
        ∑ x ∈ (Finset.univ : Finset a) with 0 < d x, f x := by
    simpa [f, d] using
      (Finset.sum_subtype_eq_sum_filter
        (s := (Finset.univ : Finset a))
        (p := fun x => 0 < d x)
        (f := f))
  have hfilter :
      (∑ x ∈ (Finset.univ : Finset a) with 0 < d x, f x) =
        ∑ x, f x := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxpos : 0 < d x
    · simp [hxpos]
    · have hdx : d x = 0 := by
        exact le_antisymm (not_lt.mp hxpos) (hN.eigenvalues_nonneg x)
      have hxpow : d x ^ s = 0 := by
        simpa [hdx] using Real.zero_rpow hs
      simp [hxpos, f, hxpow]
  simpa [psdSupportIsometry, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.diagonal, f, U] using hsub.trans hfilter
