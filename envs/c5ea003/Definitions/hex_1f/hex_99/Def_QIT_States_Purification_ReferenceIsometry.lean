-- Prove2me | Definitions.hex_1f.hex_99.Def_QIT_States_Purification_ReferenceIsometry
-- name    : QIT_States_Purification_ReferenceIsometry
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T02:00:21.102653+00:00
-- url     : https://prove2.me/theorems/1f9913b5-c0a1-5404-aec9-b8d11ece2dde
-- title:
--   Reference-system isometries
-- statement:
--   This module fixes the matrix convention for an isometry acting only on a
--   purifying reference register. The source-system convention follows the
--   purification equivalence route registered from [Wilde2011Qst,
--   qit-notes.tex:10320-10338] and [Gour2024Resources, BookQRT.tex:2051-2069]:
--   two purifications of the same target state are compared by an isometry on the
--   reference system.
--
--   A matrix isometry from reference system `r₁` into reference system `r₂`.  The matrix has rows indexed by the output reference and columns indexed by the input reference; the convention is `Vᴴ * V = 1`. The reference-indexed block of a bipartite matrix at fixed target entries. Apply a reference isometry to the reference side of a bipartite matrix.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/States/Purification/ReferenceIsometry.lean

import Definitions.hex_78.hex_17.Def_QIT_States_Purification_Predicate
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/





/-!
# Reference-system isometries

This module fixes the matrix convention for an isometry acting only on a
purifying reference register. The source-system convention follows the
purification equivalence route registered from [Wilde2011Qst,
qit-notes.tex:10320-10338] and [Gour2024Resources, BookQRT.tex:2051-2069]:
two purifications of the same target state are compared by an isometry on the
reference system.
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v w

noncomputable section

/-- A matrix isometry from reference system `r₁` into reference system `r₂`.

The matrix has rows indexed by the output reference and columns indexed by the
input reference; the convention is `Vᴴ * V = 1`. -/
structure ReferenceIsometry (r₁ : Type u) (r₂ : Type v)
    [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂] where
  matrix : Matrix r₂ r₁ Complex
  isometry : Matrix.conjTranspose matrix * matrix = 1

namespace ReferenceIsometry

variable {r₁ : Type u} {r₂ : Type v} {a : Type w}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]

variable (V : ReferenceIsometry r₁ r₂)





variable {r₃ : Type w} [Fintype r₃] [DecidableEq r₃]



/-- The reference-indexed block of a bipartite matrix at fixed target entries. -/
def targetBlock (X : CMatrix (Prod r₁ a)) (x y : a) : CMatrix r₁ :=
  fun i j => X (i, x) (j, y)

/-- Apply a reference isometry to the reference side of a bipartite matrix. -/
def applyMatrix (X : CMatrix (Prod r₁ a)) : CMatrix (Prod r₂ a) :=
  fun x y => (V.matrix * targetBlock X x.2 y.2 * Matrix.conjTranspose V.matrix) x.1 y.1

/-- The reference-indexed block of a bipartite matrix when the reference
register is the right product factor. -/
def rightBlock (X : CMatrix (Prod a r₁)) (x y : a) : CMatrix r₁ :=
  fun i j => X (x, i) (y, j)

/-- Apply a reference isometry to the right factor of a bipartite matrix.  This
is the input-first counterpart to `applyMatrix`, useful when a channel acts on
the left/input factor and the purifying reference is on the right. -/
def applyMatrixRight (X : CMatrix (Prod a r₁)) : CMatrix (Prod a r₂) :=
  fun x y => (V.matrix * rightBlock X x.1 y.1 * Matrix.conjTranspose V.matrix) x.2 y.2

/-- Apply a reference isometry to the reference side of a bipartite amplitude. -/
def applyAmp (ψ : Prod r₁ a -> Complex) : Prod r₂ a -> Complex :=
  fun x => V.matrix.mulVec (fun i : r₁ => ψ (i, x.2)) x.1

/-- Apply a reference isometry to the right factor of a bipartite amplitude. -/
def applyAmpRight (ψ : Prod a r₁ -> Complex) : Prod a r₂ -> Complex :=
  fun x => V.matrix.mulVec (fun i : r₁ => ψ (x.1, i)) x.2

/-- Applying a reference isometry to amplitudes matches conjugating the rank-one matrix. -/
theorem rankOne_applyAmp (ψ : Prod r₁ a -> Complex) :
    rankOneMatrix (V.applyAmp ψ) = V.applyMatrix (rankOneMatrix ψ) := by
  ext x y
  simp [rankOneMatrix, applyAmp, applyMatrix, targetBlock, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul,
    Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]



/-- Conjugating a reference block by an isometry preserves its trace. -/
theorem trace_apply_block (B : CMatrix r₁) :
    (V.matrix * B * Matrix.conjTranspose V.matrix).trace = B.trace := by
  rw [Matrix.trace_mul_cycle, V.isometry, Matrix.one_mul]

/-- Applying a reference isometry does not change the target marginal. -/
theorem partialTraceA_applyMatrix (X : CMatrix (Prod r₁ a)) :
    partialTraceA (a := r₂) (b := a) (V.applyMatrix X) =
      partialTraceA (a := r₁) (b := a) X := by
  ext x y
  exact V.trace_apply_block (targetBlock X x y)











/-- Apply a reference isometry to a bipartite pure vector. -/
def applyPureVector [Fintype a] [DecidableEq a] (Ψ : PureVector (Prod r₁ a)) :
    PureVector (Prod r₂ a) where
  amp := V.applyAmp Ψ.amp
  trace_rankOne_eq_one := by
    have h := congrArg Matrix.trace (V.partialTraceA_applyMatrix (rankOneMatrix Ψ.amp))
    rw [partialTraceA_trace, partialTraceA_trace] at h
    rw [V.rankOne_applyAmp Ψ.amp, h, Ψ.trace_rankOne_eq_one]





/-- Apply a reference isometry to the right factor of a bipartite pure vector. -/
def applyPureVectorRight [Fintype a] [DecidableEq a] (Ψ : PureVector (Prod a r₁)) :
    PureVector (Prod a r₂) :=
  (V.applyPureVector (Ψ.reindex (Equiv.prodComm a r₁))).reindex (Equiv.prodComm r₂ a)









variable {r₃ : Type*} {r₄ : Type*}
variable [Fintype r₃] [DecidableEq r₃] [Fintype r₄] [DecidableEq r₄]

/-- Product of two reference isometries, with matrix convention matching the
recursive `TensorPower` convention. -/
def prod (V : ReferenceIsometry r₁ r₂) (W : ReferenceIsometry r₃ r₄) :
    ReferenceIsometry (Prod r₁ r₃) (Prod r₂ r₄) where
  matrix := Matrix.kronecker V.matrix W.matrix
  isometry := by
    change (V.matrix.kronecker W.matrix).conjTranspose *
        V.matrix.kronecker W.matrix = 1
    rw [show (V.matrix.kronecker W.matrix).conjTranspose =
        Matrix.kronecker V.matrix.conjTranspose W.matrix.conjTranspose from
      Matrix.conjTranspose_kronecker V.matrix W.matrix]
    rw [show Matrix.kronecker V.matrix.conjTranspose W.matrix.conjTranspose *
          Matrix.kronecker V.matrix W.matrix =
        Matrix.kronecker (V.matrix.conjTranspose * V.matrix)
          (W.matrix.conjTranspose * W.matrix) from by
      exact (Matrix.mul_kronecker_mul V.matrix.conjTranspose V.matrix
        W.matrix.conjTranspose W.matrix).symm]
    rw [V.isometry, W.isometry]
    exact Matrix.one_kronecker_one

/-- Tensor power of a reference isometry on recursive tensor-power labels. -/
def tensorPower (V : ReferenceIsometry r₁ r₂) :
    (n : ℕ) → ReferenceIsometry (TensorPower r₁ n) (TensorPower r₂ n)
  | 0 =>
      { matrix := fun _ _ => 1
        isometry := by
          ext x y
          cases x
          cases y
          rw [Matrix.mul_apply]
          simp [TensorPower, Matrix.conjTranspose]
          change (1 : ℂ) = (1 : ℂ)
          rfl }
  | n + 1 => V.prod (tensorPower V n)

@[simp]
theorem tensorPower_succ (V : ReferenceIsometry r₁ r₂) (n : ℕ) :
    V.tensorPower (n + 1) = V.prod (V.tensorPower n) :=
  rfl

/-- Embed a reference register as the right summand of an enlarged reference
register. This is the finite-dimensional padding used when Uhlmann's theorem
needs a sufficiently large reference space. -/
def sumInr (extra : Type*) [Fintype extra] [DecidableEq extra]
    (r : Type*) [Fintype r] [DecidableEq r] :
    ReferenceIsometry r (Sum extra r) where
  matrix := fun x i =>
    match x with
    | Sum.inl _ => 0
    | Sum.inr j => if j = i then 1 else 0
  isometry := by
    classical
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose, Matrix.one_apply, eq_comm]

end ReferenceIsometry

end

end QIT


