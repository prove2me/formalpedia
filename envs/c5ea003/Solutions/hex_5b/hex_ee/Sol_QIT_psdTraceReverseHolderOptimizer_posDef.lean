-- Prove2me | solution 1 for QIT.psdTraceReverseHolderOptimizer_posDef
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:42:54.942729+00:00
-- url     : https://prove2.me/submissions/c1f2739d-b318-4479-b6c8-7d6c2164dca4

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
    {M : CMatrix a} (hM : M.PosSemidef)
    {p : ℝ}
    (hSpos : 0 < psdTracePower M hM p)
    (heig_pos : ∀ i, 0 < hM.isHermitian.eigenvalues i) :
    (psdTraceReverseHolderOptimizer M hM p).PosDef := by
  classical
  let U : Matrix.unitaryGroup a ℂ := hM.isHermitian.eigenvectorUnitary
  let d : a → ℝ := fun i => hM.isHermitian.eigenvalues i
  let S : ℝ := psdTracePower M hM p
  let n : a → ℝ := fun i => d i ^ p / S
  have hSposS : 0 < S := by
    simpa [S] using hSpos
  have hn_pos : ∀ i, 0 < n i := by
    intro i
    exact div_pos (Real.rpow_pos_of_pos (by simpa [d] using heig_pos i) p) hSposS
  have hdiag :
      (Matrix.diagonal (fun i => ((n i : ℝ) : ℂ)) : CMatrix a).PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i
    change 0 < ((n i : ℝ) : ℂ)
    exact_mod_cast hn_pos i
  have hconj :
      ((U : CMatrix a) *
          (Matrix.diagonal (fun i => ((n i : ℝ) : ℂ)) : CMatrix a) *
          star (U : CMatrix a)).PosDef := by
    rw [Matrix.IsUnit.posDef_star_right_conjugate_iff
      (Unitary.isUnit_coe : IsUnit (U : CMatrix a))]
    exact hdiag
  simpa [psdTraceReverseHolderOptimizer, U, d, S, n] using hconj
