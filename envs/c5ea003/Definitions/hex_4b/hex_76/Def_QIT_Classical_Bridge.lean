-- Prove2me | Definitions.hex_4b.hex_76.Def_QIT_Classical_Bridge
-- name    : QIT_Classical_Bridge
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:50.94149+00:00
-- url     : https://prove2.me/theorems/4b76dcc4-121f-5cd4-9294-40a33e0df29c
-- title:
--   Local classical bridge
-- statement:
--   This module ties the local classical-register view to cq-state marginals and
--   POVM measurement outputs. Classical systems are represented as diagonal
--   matrices in a fixed finite basis, following the classical-system and
--   classical-quantum decompositions in [Tomamichel2015FiniteResources,
--   prelim.tex:321-327,617-624] and the measurement-output route in
--   [Tomamichel2015FiniteResources, prelim.tex:813-817].
--
--   A classical probability distribution as a diagonal density state. The diagonal-state matrix is the diagonal matrix of probabilities. The diagonal entry of a classical diagonal state is its probability.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Classical/Bridge.lean

import Definitions.hex_89.hex_67.Def_QIT_Classical_CQState
import Definitions.hex_db.hex_62.Def_QIT_Core_POVMProbability
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.BigOperators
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
# Local classical bridge

This module ties the local classical-register view to cq-state marginals and
POVM measurement outputs. Classical systems are represented as diagonal
matrices in a fixed finite basis, following the classical-system and
classical-quantum decompositions in [Tomamichel2015FiniteResources,
prelim.tex:321-327,617-624] and the measurement-output route in
[Tomamichel2015FiniteResources, prelim.tex:813-817].
-/


open scoped ComplexOrder MatrixOrder NNReal

namespace QIT
namespace Classical

universe u v

noncomputable section

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]

/-- A classical probability distribution as a diagonal density state. -/
def diagonalState (p : ι → ℝ≥0) (hsum : ∑ i, p i = 1) : State ι where
  matrix := Matrix.diagonal fun i => (p i : ℂ)
  pos := by
    exact Matrix.PosSemidef.diagonal fun i => by
      simp
  trace_eq_one := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.diagonal_apply_eq]
    simpa using congrArg (fun r : ℝ≥0 => (r : ℂ)) hsum

/-- The diagonal-state matrix is the diagonal matrix of probabilities. -/
@[simp]
theorem diagonalState_matrix (p : ι → ℝ≥0) (hsum : ∑ i, p i = 1) :
    (diagonalState p hsum).matrix = Matrix.diagonal fun i => (p i : ℂ) := by
  rfl

/-- The diagonal entry of a classical diagonal state is its probability. -/
@[simp]
theorem diagonalState_apply_self (p : ι → ℝ≥0) (hsum : ∑ i, p i = 1) (i : ι) :
    (diagonalState p hsum).matrix i i = (p i : ℂ) := by
  simp [diagonalState]

/-- Off-diagonal entries of a classical diagonal state vanish. -/
@[simp]
theorem diagonalState_apply_ne (p : ι → ℝ≥0) (hsum : ∑ i, p i = 1) {i j : ι}
    (h : i ≠ j) :
    (diagonalState p hsum).matrix i j = 0 := by
  simp [diagonalState, Matrix.diagonal_apply_ne _ h]

/-- The pure classical basis state supported on one label. -/
def basisState (x : ι) : State ι where
  matrix := Matrix.single x x (1 : ℂ)
  pos := posSemidef_single x
  trace_eq_one := by
    rw [trace_single_one, if_pos rfl]

@[simp]
theorem basisState_matrix (x : ι) :
    (basisState x).matrix = Matrix.single x x (1 : ℂ) :=
  rfl

@[simp]
theorem basisState_prod_matrix_apply
    {a : Type v} [Fintype a] [DecidableEq a]
    (x y y' : ι) (σ : State a) (i j : a) :
    ((basisState x).prod σ).matrix (y, i) (y', j) =
      Matrix.single x x (1 : ℂ) y y' * σ.matrix i j := by
  rfl

variable [Fintype a] [DecidableEq a]









variable {y : Type u}
variable [Fintype y] [DecidableEq y]

/-- The classical state associated to a POVM measurement output. -/
def measuredState (M : POVM y a) (rho : State a) : State y :=
  diagonalState (fun outcome => M.prob rho outcome) (M.sum_prob rho)



/-- Measured-state diagonal entries are the POVM outcome probabilities. -/
@[simp]
theorem measuredState_apply_self (M : POVM y a) (rho : State a) (outcome : y) :
    (measuredState M rho).matrix outcome outcome = (M.prob rho outcome : ℂ) := by
  simp [measuredState]

/-- Off-diagonal entries of measured classical states vanish. -/
@[simp]
theorem measuredState_apply_ne (M : POVM y a) (rho : State a) {outcome outcome' : y}
    (h : outcome ≠ outcome') :
    (measuredState M rho).matrix outcome outcome' = 0 := by
  simp [measuredState, diagonalState_apply_ne _ _ h]



end

end Classical
end QIT


