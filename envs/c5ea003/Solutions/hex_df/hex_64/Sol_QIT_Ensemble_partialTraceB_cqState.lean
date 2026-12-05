-- Prove2me | solution 1 for QIT.Ensemble.partialTraceB_cqState
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:28:26.84043+00:00
-- url     : https://prove2.me/submissions/84c5da40-7c16-4549-b8d4-2aa4066ffbd3

import Definitions.hex_89.hex_67.Def_QIT_Classical_CQState
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.NNReal.Basic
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
# Classical-quantum states from ensembles

A classical-quantum (cq) state rho_XQ = Sum_x p_x |x><x|_X (x) rho_x is built
from a finite ensemble by block-diagonal embedding of each member state in the
classical register, instantiating the cq-state decomposition in the source
material [Tomamichel2015FiniteResources, prelim.tex:617-624].
-/



open scoped ComplexOrder MatrixOrder NNReal

open QIT

universe u v



variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a]
variable [DecidableEq ι] [DecidableEq a]

open QIT
open QIT.Ensemble

theorem solution (E : Ensemble ι a) :
    partialTraceB (E.cqState.matrix) = Matrix.diagonal (fun x => ((E.probs x : ℂ))) := by
  ext x x'
  simp only [cqState_matrix, partialTraceB, Matrix.sum_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
  by_cases h : x = x'
  · subst h
    rw [if_pos rfl]
    have key : ∀ (i : a),
        (∑ c : ι, (E.probs c • (Matrix.single c c (1 : ℂ) x x * (E.states c).matrix i i) : ℂ)) =
          (E.probs x • (E.states x).matrix i i : ℂ) := by
      intro i
      rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
          fun c _ hc => by
            have hz : Matrix.single c c (1 : ℂ) x x = 0 := by
              rw [Matrix.single_apply, if_neg fun hcc => hc hcc.1]
            rw [hz, zero_mul, smul_zero]]
      simp only [Matrix.single_apply, and_self_iff, if_true, one_mul]
    simp only [key]
    rw [← Finset.smul_sum]
    show (E.probs x) • ((E.states x).matrix.trace) = ↑↑(E.probs x)
    rw [(E.states x).trace_eq_one, Algebra.smul_def, mul_one]
    rfl
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz : Matrix.single j j (1 : ℂ) x x' = 0 := by
      rw [Matrix.single_apply, if_neg fun hcc => h (hcc.1.symm.trans hcc.2)]
    rw [hz, zero_mul, smul_zero]
