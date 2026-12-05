-- Prove2me | Definitions.hex_db.hex_62.Def_QIT_Core_POVMProbability
-- name    : QIT_Core_POVMProbability
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:31.708457+00:00
-- url     : https://prove2.me/theorems/db627f4b-5223-575b-8049-1fb24f470fd2
-- title:
--   POVM outcome probabilities
-- statement:
--   Finite POVM outcome probabilities are extracted from the measured classical
--   state of `Channel.measure`, following the Born-rule measurement map
--   [Tomamichel2015FiniteResources, prelim.tex:813-817].
--
--   The Born-rule probability of outcome `outcome` for state `rho`. POVM outcome probabilities sum to one. The state obtained by embedding a system into a larger finite space through an isometry.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Core/POVMProbability.lean

import Definitions.hex_7e.hex_01.Def_QIT_Core_Channel
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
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
# POVM outcome probabilities

Finite POVM outcome probabilities are extracted from the measured classical
state of `Channel.measure`, following the Born-rule measurement map
[Tomamichel2015FiniteResources, prelim.tex:813-817].
-/


open scoped ComplexOrder MatrixOrder NNReal

namespace QIT

universe u v w

noncomputable section

namespace POVM

variable {y : Type u} {a : Type v}
variable [Fintype y] [DecidableEq y] [Fintype a] [DecidableEq a]

/-- The Born-rule probability of outcome `outcome` for state `rho`. -/
def prob (M : POVM y a) (rho : State a) (outcome : y) : ℝ≥0 :=
  let sigma := (Channel.measure M).applyState rho
  ⟨Complex.re (sigma.matrix outcome outcome),
    (Complex.nonneg_iff.mp (sigma.pos.diag_nonneg (i := outcome))).1⟩

/-- POVM outcome probabilities sum to one. -/
theorem sum_prob (M : POVM y a) (rho : State a) :
    ∑ outcome, M.prob rho outcome = 1 := by
  let sigma := (Channel.measure M).applyState rho
  change ∑ outcome, (⟨Complex.re (sigma.matrix outcome outcome),
    (Complex.nonneg_iff.mp (sigma.pos.diag_nonneg (i := outcome))).1⟩ : ℝ≥0) = 1
  apply NNReal.eq
  have htrace_re : Complex.re sigma.matrix.trace = 1 := by
    rw [sigma.trace_eq_one]
    simp
  rw [Matrix.trace, Complex.re_sum] at htrace_re
  let f : y → ℝ≥0 := fun outcome =>
    ⟨Complex.re (sigma.matrix outcome outcome),
      (Complex.nonneg_iff.mp (sigma.pos.diag_nonneg (i := outcome))).1⟩
  change ((∑ outcome, f outcome : ℝ≥0) : ℝ) = (1 : ℝ)
  calc
    ((∑ outcome, f outcome : ℝ≥0) : ℝ) =
        ∑ outcome, (f outcome : ℝ) := by
      simp
    _ = ∑ outcome, Complex.re (sigma.matrix outcome outcome) := by
      refine Finset.sum_congr rfl fun outcome _ => ?_
      rfl
    _ = 1 := by simpa using htrace_re





variable {b : Type w} [Fintype b] [DecidableEq b]

/-- The state obtained by embedding a system into a larger finite space through
an isometry. -/
def isometryLiftState (rho : State a) (V : Matrix b a ℂ)
    (_hV : Matrix.conjTranspose V * V = 1) : State b where
  matrix := V * rho.matrix * Matrix.conjTranspose V
  pos := rho.pos.mul_mul_conjTranspose_same V
  trace_eq_one := by
    calc
      (V * rho.matrix * Matrix.conjTranspose V).trace =
          ((Matrix.conjTranspose V * V) * rho.matrix).trace := by
            rw [Matrix.trace_mul_cycle]
      _ = rho.matrix.trace := by
            rw [_hV, Matrix.one_mul]
      _ = 1 := rho.trace_eq_one

@[simp]
theorem isometryLiftState_matrix (rho : State a) (V : Matrix b a ℂ)
    (hV : Matrix.conjTranspose V * V = 1) :
    (isometryLiftState rho V hV).matrix = V * rho.matrix * Matrix.conjTranspose V :=
  rfl



end POVM

end

end QIT


