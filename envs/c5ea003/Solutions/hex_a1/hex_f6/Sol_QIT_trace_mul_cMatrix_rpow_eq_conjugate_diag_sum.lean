-- Prove2me | solution 1 for QIT.trace_mul_cMatrix_rpow_eq_conjugate_diag_sum
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:49:00.368863+00:00
-- url     : https://prove2.me/submissions/f40cd2f4-f3e7-4122-94b0-fd0a65e570a6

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
    (M : CMatrix a) {N : CMatrix a} (hN : N.PosSemidef) (s : ℝ) :
    ((M * CFC.rpow N s).trace).re =
      ∑ i,
        ((star (hN.isHermitian.eigenvectorUnitary : CMatrix a) * M *
          (hN.isHermitian.eigenvectorUnitary : CMatrix a)) i i).re *
            hN.isHermitian.eigenvalues i ^ s := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hN.isHermitian.eigenvectorUnitary
  let D : CMatrix a := Matrix.diagonal
    (fun i => ((hN.isHermitian.eigenvalues i ^ s : ℝ) : ℂ))
  have hpow : CFC.rpow N s = (U : CMatrix a) * D * star (U : CMatrix a) := by
    simpa [U, D] using cMatrix_rpow_eq_eigenbasis_diagonal hN s
  have htrace :
      (M * CFC.rpow N s).trace =
        ((star (U : CMatrix a) * M * (U : CMatrix a)) * D).trace := by
    rw [hpow]
    calc
      (M * ((U : CMatrix a) * D * star (U : CMatrix a))).trace
          = (((M * (U : CMatrix a)) * D) * star (U : CMatrix a)).trace := by
              noncomm_ring
      _ = (star (U : CMatrix a) * ((M * (U : CMatrix a)) * D)).trace := by
              exact Matrix.trace_mul_comm (((M * (U : CMatrix a)) * D))
                (star (U : CMatrix a))
      _ = ((star (U : CMatrix a) * M * (U : CMatrix a)) * D).trace := by
              noncomm_ring
  have hdiag :
      (((star (U : CMatrix a) * M * (U : CMatrix a)) * D).trace).re =
        ∑ i,
          ((star (U : CMatrix a) * M * (U : CMatrix a)) i i).re *
            hN.isHermitian.eigenvalues i ^ s := by
    simp [D, Matrix.trace, Matrix.diagonal, Matrix.mul_apply, Complex.mul_re]
  rw [htrace, hdiag]
