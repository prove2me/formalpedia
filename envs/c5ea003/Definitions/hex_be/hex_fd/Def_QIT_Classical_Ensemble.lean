-- Prove2me | Definitions.hex_be.hex_fd.Def_QIT_Classical_Ensemble
-- name    : QIT_Classical_Ensemble
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:59:33.69172+00:00
-- url     : https://prove2.me/theorems/befdd511-f0cd-58a2-90d6-5aa5d0f9d36a
-- title:
--   Finite ensembles of states
-- statement:
--   A finite indexed ensemble pairs a probability distribution over a finite
--   index type with a density state at each index. The average (mean) state is
--   the convex combination of the member states weighted by the distribution,
--   instantiating the convex-set construction for density states in the source
--   material [Tomamichel2015FiniteResources, prelim.tex:431-431].
--
--   A finite indexed ensemble of density states with a probability weight. Nonnegative weights summing to one. The weights form a probability distribution.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Classical/Ensemble.lean

import Definitions.hex_cb.hex_39.Def_QIT_Core_State
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.NNReal.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/







/-!
# Finite ensembles of states

A finite indexed ensemble pairs a probability distribution over a finite
index type with a density state at each index. The average (mean) state is
the convex combination of the member states weighted by the distribution,
instantiating the convex-set construction for density states in the source
material [Tomamichel2015FiniteResources, prelim.tex:431-431].
-/


open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v w

noncomputable section

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a] [DecidableEq a]

/-- A finite indexed ensemble of density states with a probability weight. -/
structure Ensemble (ι : Type u) (a : Type v) [Fintype ι] [Fintype a] [DecidableEq a] where
  /-- Nonnegative weights summing to one. -/
  probs : ι → ℝ≥0
  /-- The weights form a probability distribution. -/
  weights_sum : (∑ i, probs i) = 1
  /-- The density state at each index. -/
  states : ι → State a

namespace Ensemble

variable {E : Ensemble ι a}

/-- Relabel a finite ensemble along an equivalence of its classical index type. -/
def relabelIndex {κ : Type w} [Fintype κ]
    (E : Ensemble ι a) (e : κ ≃ ι) : Ensemble κ a where
  probs k := E.probs (e k)
  weights_sum := by
    calc
      ∑ k, E.probs (e k) = ∑ i, E.probs i :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = 1 := E.weights_sum
  states k := E.states (e k)

@[simp]
theorem relabelIndex_probs {κ : Type w} [Fintype κ]
    (E : Ensemble ι a) (e : κ ≃ ι) (k : κ) :
    (E.relabelIndex e).probs k = E.probs (e k) :=
  rfl

@[simp]
theorem relabelIndex_states {κ : Type w} [Fintype κ]
    (E : Ensemble ι a) (e : κ ≃ ι) (k : κ) :
    (E.relabelIndex e).states k = E.states (e k) :=
  rfl





/-- The average (mean) state of an ensemble, the convex combination weighted by `probs`. -/
def averageState (E : Ensemble ι a) : State a where
  matrix := ∑ i, (E.probs i) • (E.states i).matrix
  pos := by
    exact Matrix.posSemidef_sum Finset.univ fun i _ =>
      (E.states i).pos.smul (NNReal.coe_nonneg (E.probs i))
  trace_eq_one := by
    simp only [Matrix.trace_sum, Matrix.trace_smul]
    rw [show (∑ i, E.probs i • ((E.states i).matrix.trace)) =
          (∑ i, E.probs i • (1 : ℂ)) from by
          congr 1; ext i; rw [(E.states i).trace_eq_one]]
    rw [Finset.sum_congr rfl fun i _ => (Algebra.algebraMap_eq_smul_one _).symm]
    rw [← map_sum (algebraMap ℝ≥0 ℂ) E.probs Finset.univ, E.weights_sum, map_one]

/-- The average state's matrix is the weighted sum of the member matrices. -/
@[simp]
theorem averageState_matrix (E : Ensemble ι a) :
    E.averageState.matrix = ∑ i, (E.probs i) • (E.states i).matrix := by
  rfl

/-- Relabeling the classical index of an ensemble preserves its average state. -/
@[simp]
theorem relabelIndex_averageState {κ : Type w} [Fintype κ]
    (E : Ensemble ι a) (e : κ ≃ ι) :
    (E.relabelIndex e).averageState = E.averageState := by
  apply State.ext
  rw [averageState_matrix, averageState_matrix]
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)





end Ensemble

end

end QIT


