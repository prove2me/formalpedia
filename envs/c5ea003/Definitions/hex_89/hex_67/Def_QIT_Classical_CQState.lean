-- Prove2me | Definitions.hex_89.hex_67.Def_QIT_Classical_CQState
-- name    : QIT_Classical_CQState
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:31.329335+00:00
-- url     : https://prove2.me/theorems/8967325a-6244-5c18-ba36-9f98fc97be52
-- title:
--   Classical-quantum states from ensembles
-- statement:
--   A classical-quantum (cq) state rho_XQ = Sum_x p_x |x><x|_X (x) rho_x is built
--   from a finite ensemble by block-diagonal embedding of each member state in the
--   classical register, instantiating the cq-state decomposition in the source
--   material [Tomamichel2015FiniteResources, prelim.tex:617-624].
--
--   The classical-quantum state rho_XQ = Sum_x p_x |x><x|_X (x) rho_x. The cq state's matrix is the weighted Kronecker sum. Extract the `(x, x')` classical block of a matrix on a classical-quantum product.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Classical/CQState.lean

import Definitions.hex_be.hex_fd.Def_QIT_Classical_Ensemble
import Definitions.hex_e9.hex_07.Def_QIT_States_TraceNorm_Distance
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

namespace QIT

universe u v

noncomputable section

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a]
variable [DecidableEq ι] [DecidableEq a]

namespace Ensemble

/-- The classical-quantum state rho_XQ = Sum_x p_x |x><x|_X (x) rho_x. -/
def cqState (E : Ensemble ι a) : State (Prod ι a) where
  matrix := ∑ x, (E.probs x) • Matrix.kronecker (Matrix.single x x (1 : ℂ)) (E.states x).matrix
  pos := by
    exact Matrix.posSemidef_sum Finset.univ fun x _ =>
      ((posSemidef_single x).kronecker (E.states x).pos).smul (NNReal.coe_nonneg (E.probs x))
  trace_eq_one := by
    have hkr : ∀ x, (Matrix.kronecker (Matrix.single x x (1 : ℂ)) (E.states x).matrix).trace =
        (Matrix.single x x (1 : ℂ)).trace * (E.states x).matrix.trace := fun x =>
      Matrix.trace_kronecker _ _
    simp only [Matrix.trace_sum, Matrix.trace_smul]
    rw [Finset.sum_congr rfl fun x _ => by rw [hkr x, trace_single_one, if_pos rfl, one_mul,
      (E.states x).trace_eq_one]]
    rw [Finset.sum_congr rfl fun x _ => (Algebra.algebraMap_eq_smul_one _).symm]
    rw [← map_sum (algebraMap ℝ≥0 ℂ) E.probs Finset.univ, E.weights_sum, map_one]

/-- The cq state's matrix is the weighted Kronecker sum. -/
@[simp]
theorem cqState_matrix (E : Ensemble ι a) :
    E.cqState.matrix =
      ∑ x, (E.probs x) • Matrix.kronecker (Matrix.single x x (1 : ℂ)) (E.states x).matrix := by
  rfl







end Ensemble

namespace Classical

variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]

/-- Extract the `(x, x')` classical block of a matrix on a classical-quantum product. -/
def block (X : CMatrix (Prod ι a)) (x x' : ι) : CMatrix a := fun i j => X (x, i) (x', j)

/-- Reconstruct a block-diagonal classical-quantum matrix from quantum blocks. -/
def blockDiagonal (blocks : ι → CMatrix a) : CMatrix (Prod ι a) :=
  ∑ x, Matrix.kronecker (Matrix.single x x (1 : ℂ)) (blocks x)

/-- Extracting a diagonal block from a block-diagonal matrix recovers that block. -/
@[simp]
theorem blockDiagonal_block_self (blocks : ι → CMatrix a) (x : ι) :
    block (blockDiagonal blocks) x x = blocks x := by
  ext i j
  simp only [block, blockDiagonal, Matrix.sum_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
      fun y _ hy => by
        have hz : Matrix.single y y (1 : ℂ) x x = 0 := by
          rw [Matrix.single_apply, if_neg fun hyy => hy hyy.1]
        rw [hz, zero_mul]]
  simp only [Matrix.single_apply, and_self_iff, if_true, one_mul]

/-- Off-diagonal classical blocks of a block-diagonal matrix vanish. -/
@[simp]
theorem blockDiagonal_block_ne (blocks : ι → CMatrix a) {x x' : ι} (h : x ≠ x') :
    block (blockDiagonal blocks) x x' = 0 := by
  ext i j
  simp only [block, blockDiagonal, Matrix.sum_apply, Matrix.kronecker,
    Matrix.kroneckerMap_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  have hz : Matrix.single y y (1 : ℂ) x x' = 0 := by
    rw [Matrix.single_apply, if_neg fun hyy => h (hyy.1.symm.trans hyy.2)]
  rw [hz, zero_mul]







variable [Fintype a] [DecidableEq a]

omit [DecidableEq a] in
/-- A block-diagonal classical-quantum matrix is positive semidefinite when
all diagonal blocks are positive semidefinite. -/
theorem blockDiagonal_posSemidef (blocks : ι → CMatrix a)
    (hblocks : ∀ x, (blocks x).PosSemidef) :
    (blockDiagonal blocks).PosSemidef := by
  classical
  unfold blockDiagonal
  exact Matrix.posSemidef_sum Finset.univ fun x _ =>
    (posSemidef_single x).kronecker (hblocks x)

omit [DecidableEq a] in
/-- The trace of a block-diagonal classical-quantum matrix is the sum of the
traces of its diagonal blocks. -/
@[simp]
theorem blockDiagonal_trace (blocks : ι → CMatrix a) :
    (blockDiagonal blocks).trace = ∑ x, (blocks x).trace := by
  classical
  unfold blockDiagonal
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hkr :
      ((Matrix.kronecker (Matrix.single x x (1 : ℂ)) (blocks x)).trace) =
        (Matrix.single x x (1 : ℂ)).trace * (blocks x).trace :=
    Matrix.trace_kronecker _ _
  rw [hkr, trace_single_one, if_pos rfl]
  simp













/-- The cq-state matrix is reconstructed from the weighted diagonal quantum blocks. -/
theorem cqState_eq_blockDiagonal (E : Ensemble ι a) :
    E.cqState.matrix = blockDiagonal fun x => (E.probs x : ℂ) • (E.states x).matrix := by
  ext xi xj
  simp only [Ensemble.cqState_matrix, blockDiagonal, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.kronecker, Matrix.kroneckerMap_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Algebra.smul_def]
  rw [show (algebraMap ℝ≥0 ℂ) (E.probs x) = (E.probs x : ℂ) by rfl]
  ring

/-- The `(x, x)` block of a cq-state is the weighted quantum state for `x`. -/
@[simp]
theorem cqState_block_self (E : Ensemble ι a) (x : ι) :
    block E.cqState.matrix x x = (E.probs x : ℂ) • (E.states x).matrix := by
  rw [cqState_eq_blockDiagonal]
  exact blockDiagonal_block_self (fun y => (E.probs y : ℂ) • (E.states y).matrix) x

/-- Distinct classical labels have zero off-diagonal cq-state blocks. -/
@[simp]
theorem cqState_block_ne (E : Ensemble ι a) {x x' : ι} (h : x ≠ x') :
    block E.cqState.matrix x x' = 0 := by
  rw [cqState_eq_blockDiagonal]
  exact blockDiagonal_block_ne (fun y => (E.probs y : ℂ) • (E.states y).matrix) h





/-- The cq-state matrix is the weighted Kronecker sum. -/
@[simp]
theorem cqState_matrix (E : Ensemble ι a) :
    E.cqState.matrix =
      ∑ x, (E.probs x) • Matrix.kronecker (Matrix.single x x (1 : ℂ)) (E.states x).matrix := by
  rfl





end Classical

end

end QIT


