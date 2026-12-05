-- Prove2me | solution 1 for QIT.cMatrix_rpow_isometry_conj
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:35:32.457888+00:00
-- url     : https://prove2.me/submissions/5b3230a4-8a81-439c-b45b-7bb2543c4a66

import Definitions.hex_c9.hex_3d.Def_QIT_States_Schatten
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

attribute [local instance] QIT.cMatrixNonUnitalCStarAlgebraForSchattenContinuity QIT.cMatrixCStarAlgebraForSchattenContinuity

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





















section RpowContinuity

open scoped Matrix.Norms.L2Operator





local instance matrixNormalCFCForSchattenContinuity
    (n : Type*) [Fintype n] [DecidableEq n] :
    ContinuousFunctionalCalculus ℂ (Matrix n n ℂ) IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus





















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























open scoped Matrix.Norms.L2Operator

attribute [local instance] QIT.matrixNormalCFCForSchattenContinuity

theorem solution
    {r : Type v} [Fintype r] [DecidableEq r]
    (V : Matrix r a ℂ) {A : CMatrix a} (hA : A.PosSemidef)
    (hV : Matrix.conjTranspose V * V = (1 : CMatrix a))
    {s : ℝ} (hs : 0 < s) :
    CFC.rpow (V * A * Matrix.conjTranspose V) s =
      V * CFC.rpow A s * Matrix.conjTranspose V := by
  change (V * A * Matrix.conjTranspose V) ^ s =
    V * (A ^ s) * Matrix.conjTranspose V
  let φ := Matrix.isometryConjNonUnitalStarAlgHom V hV
  have hA_nonneg : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hVA : (V * A * Matrix.conjTranspose V).PosSemidef :=
    hA.mul_mul_conjTranspose_same V
  have hVA_nonneg : 0 ≤ V * A * Matrix.conjTranspose V :=
    Matrix.nonneg_iff_posSemidef.mpr hVA
  rw [CFC.rpow_eq_cfc_real (a := V * A * Matrix.conjTranspose V)
    (y := s) hVA_nonneg]
  rw [CFC.rpow_eq_cfc_real (a := A) (y := s) hA_nonneg]
  have hf0 : (fun x : ℝ => x ^ s) 0 = 0 :=
    Real.zero_rpow (ne_of_gt hs)
  have hmap := NonUnitalStarAlgHom.map_cfcₙ (φ := φ) (R := ℝ) (S := ℂ)
    (f := fun x : ℝ => x ^ s) (a := A)
    (hf₀ := hf0)
    (hf := (Real.continuous_rpow_const (le_of_lt hs)).continuousOn)
    (hφ := by
      dsimp [φ, Matrix.isometryConjNonUnitalStarAlgHom]
      refine continuous_matrix ?_
      intro i j
      change Continuous fun A : CMatrix a =>
        (V * A * Matrix.conjTranspose V) i j
      simp only [Matrix.mul_apply]
      fun_prop)
    (ha := by cfc_tac)
    (hφa := by cfc_tac)
  rw [cfcₙ_eq_cfc (f := fun x : ℝ => x ^ s) (a := A)
      ((Real.continuous_rpow_const (le_of_lt hs)).continuousOn) hf0] at hmap
  have hphiA : φ A = V * A * Matrix.conjTranspose V := rfl
  rw [hphiA] at hmap
  rw [cfcₙ_eq_cfc (f := fun x : ℝ => x ^ s)
      (a := V * A * Matrix.conjTranspose V)
      ((Real.continuous_rpow_const (le_of_lt hs)).continuousOn) hf0] at hmap
  simpa [φ, Matrix.isometryConjNonUnitalStarAlgHom] using hmap.symm
