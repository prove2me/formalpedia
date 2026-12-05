-- Prove2me | solution 1 for QIT.psdTracePower_normalized_real_smul_eq_one_of_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:48:46.36472+00:00
-- url     : https://prove2.me/submissions/718b8b95-95e1-463d-ab9b-ba68f1324f8d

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
import Theorems.hex_22.hex_48.Thm_QIT_cMatrix_rpow_real_smul_posSemidef_schatten
import Theorems.hex_d4.hex_85.Thm_QIT_psdTracePower_pos_of_ne_zero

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



























end RpowContinuity





/-- PSD power traces are homogeneous under nonnegative real scalar
multiplication. -/
theorem psdTracePower_real_smul_posSemidef
    {A : CMatrix a} (hA : A.PosSemidef) {lambda p : ℝ} (hlambda : 0 ≤ lambda) :
    psdTracePower (lambda • A : CMatrix a) (Matrix.PosSemidef.smul hA hlambda) p =
      lambda ^ p * psdTracePower A hA p := by
  rw [psdTracePower, cMatrix_rpow_real_smul_posSemidef_schatten hA hlambda,
    Matrix.trace_smul]
  simp [psdTracePower]


































































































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

theorem solution [Nonempty a]
    {C : CMatrix a} (hC : C.PosDef) {q : ℝ} (hq : 0 < q) :
    psdTracePower
        (((psdTracePower C hC.posSemidef q) ^ (-(1 / q))) • C : CMatrix a)
        (Matrix.PosSemidef.smul hC.posSemidef
          (Real.rpow_nonneg (psdTracePower_nonneg C hC.posSemidef q) (-(1 / q))))
        q = 1 := by
  let S : ℝ := psdTracePower C hC.posSemidef q
  have hCne : C ≠ 0 := by
    intro hzero
    have htr : (0 : ℂ) < C.trace := Matrix.PosDef.trace_pos hC
    rw [hzero] at htr
    simp at htr
  have hSpos : 0 < S := by
    simpa [S] using psdTracePower_pos_of_ne_zero C hC.posSemidef hCne
  have hSnonneg : 0 ≤ S := le_of_lt hSpos
  have hscale_nonneg : 0 ≤ S ^ (-(1 / q)) := Real.rpow_nonneg hSnonneg _
  change psdTracePower ((S ^ (-(1 / q))) • C : CMatrix a)
      (Matrix.PosSemidef.smul hC.posSemidef
        (Real.rpow_nonneg hSnonneg (-(1 / q)))) q = 1
  rw [psdTracePower_real_smul_posSemidef hC.posSemidef hscale_nonneg]
  have hpow : (S ^ (-(1 / q))) ^ q = S⁻¹ := by
    calc
      (S ^ (-(1 / q))) ^ q = S ^ (-(1 / q) * q) := by
        rw [← Real.rpow_mul hSpos.le]
      _ = S ^ (-1 : ℝ) := by
        congr 1
        field_simp [ne_of_gt hq]
      _ = S⁻¹ := by
        rw [Real.rpow_neg_one]
  rw [hpow]
  change S⁻¹ * S = 1
  field_simp [ne_of_gt hSpos]
