-- Prove2me | Definitions.hex_5f.hex_60.Def_QIT_Util_Matrix
-- name    : QIT_Util_Matrix
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:58:55.031422+00:00
-- url     : https://prove2.me/theorems/5f60e665-31b7-5d21-97ae-94aea6d2bad3
-- title:
--   Matrix utilities
-- statement:
--   Matrix helper definitions for finite-dimensional QIT. The partial trace names
--   follow the source notation `Tr_A` and `Tr_B`: `partialTraceA` traces out the
--   `A` system and leaves the `B` system, while `partialTraceB` traces out `B` and
--   leaves `A` [Wilde2011Qst, qit-notes.tex:7690-7706].
--
--   The partial transpose names follow the same subsystem convention on product
--   indices: `partialTransposeA` transposes only the `A` indices and
--   `partialTransposeB` transposes only the `B` indices, matching the product-basis
--   PPT convention [Horodecki2007Entanglement, ent-review-last.tex:2234-2290].
--
--   Complex square matrices over a finite system label type. Scalar multiplication as an explicit matrix-valued function. `Tr_A`: trace out the first system of a bipartite matrix.
-- source:
--   https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Util/Matrix.lean

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Basic

/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/









/-!
# Matrix utilities

Matrix helper definitions for finite-dimensional QIT. The partial trace names
follow the source notation `Tr_A` and `Tr_B`: `partialTraceA` traces out the
`A` system and leaves the `B` system, while `partialTraceB` traces out `B` and
leaves `A` [Wilde2011Qst, qit-notes.tex:7690-7706].

The partial transpose names follow the same subsystem convention on product
indices: `partialTransposeA` transposes only the `A` indices and
`partialTransposeB` transposes only the `B` indices, matching the product-basis
PPT convention [Horodecki2007Entanglement, ent-review-last.tex:2234-2290].
-/


open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

/-- Complex square matrices over a finite system label type. -/
abbrev CMatrix (a : Type u) :=
  Matrix a a Complex

/-- Scalar multiplication as an explicit matrix-valued function. -/
def matrixScale {a : Type u} (c : Complex) (M : CMatrix a) : CMatrix a :=
  fun i j => c * M i j

variable {a : Type u} {b : Type v}

/-- `Tr_A`: trace out the first system of a bipartite matrix. -/
def partialTraceA [Fintype a] (X : CMatrix (Prod a b)) : CMatrix b :=
  fun j j' => Finset.univ.sum fun i : a => X (i, j) (i, j')

/-- `Tr_B`: trace out the second system of a bipartite matrix. -/
def partialTraceB [Fintype b] (X : CMatrix (Prod a b)) : CMatrix a :=
  fun i i' => Finset.univ.sum fun j : b => X (i, j) (i', j)

/-- Partial transpose on the first subsystem of a bipartite matrix. -/
def partialTransposeA (X : CMatrix (Prod a b)) : CMatrix (Prod a b) :=
  fun x y => X (y.1, x.2) (x.1, y.2)

/-- Partial transpose on the second subsystem of a bipartite matrix. -/
def partialTransposeB (X : CMatrix (Prod a b)) : CMatrix (Prod a b) :=
  fun x y => X (x.1, y.2) (y.1, x.2)

@[simp]
theorem partialTransposeA_apply (X : CMatrix (Prod a b)) (i i' : a) (j j' : b) :
    partialTransposeA X (i, j) (i', j') = X (i', j) (i, j') :=
  rfl

@[simp]
theorem partialTransposeB_apply (X : CMatrix (Prod a b)) (i i' : a) (j j' : b) :
    partialTransposeB X (i, j) (i', j') = X (i, j') (i', j) :=
  rfl

















/-- Taking `Tr_A` preserves the full matrix trace. -/
theorem partialTraceA_trace [Fintype a] [Fintype b] (X : CMatrix (Prod a b)) :
    (partialTraceA (a := a) (b := b) X).trace = X.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp [partialTraceA, Matrix.diag]
  rw [Fintype.sum_prod_type, Finset.sum_comm]







/-- Taking `Tr_B` preserves the full matrix trace. -/
theorem partialTraceB_trace [Fintype a] [Fintype b] (X : CMatrix (Prod a b)) :
    (partialTraceB (a := a) (b := b) X).trace = X.trace := by
  rw [Matrix.trace, Matrix.trace]
  simp [partialTraceB, Matrix.diag]
  rw [Fintype.sum_prod_type]

/-- Partial transpose on the first subsystem is involutive. -/
@[simp]
theorem partialTransposeA_involutive (X : CMatrix (Prod a b)) :
    partialTransposeA (partialTransposeA X) = X := by
  ext x y
  cases x
  cases y
  rfl

/-- Partial transpose on the second subsystem is involutive. -/
@[simp]
theorem partialTransposeB_involutive (X : CMatrix (Prod a b)) :
    partialTransposeB (partialTransposeB X) = X := by
  ext x y
  cases x
  cases y
  rfl





















/-- Partial trace on the first subsystem preserves positive semidefiniteness. -/
theorem partialTraceA_posSemidef [Fintype a] [Fintype b]
    {M : CMatrix (Prod a b)} (hM : M.PosSemidef) :
    (partialTraceA M).PosSemidef := by
  let block : a → CMatrix b := fun i => M.submatrix (fun j : b => (i, j)) (fun j : b => (i, j))
  have hsum : (∑ i : a, block i).PosSemidef := by
    classical
    refine Finset.induction_on (s := Finset.univ) ?_ ?_
    · simpa using (Matrix.PosSemidef.zero : (0 : CMatrix b).PosSemidef)
    · intro i s his hs
      simpa [Finset.sum_insert his, block] using
        (hM.submatrix (fun j : b => (i, j))).add hs
  convert hsum using 1
  ext j j'
  simp [partialTraceA, block, Matrix.sum_apply]







/-- Partial trace on the second subsystem preserves positive semidefiniteness. -/
theorem partialTraceB_posSemidef [Fintype a] [Fintype b]
    {M : CMatrix (Prod a b)} (hM : M.PosSemidef) :
    (partialTraceB M).PosSemidef := by
  let block : b → CMatrix a := fun j => M.submatrix (fun i : a => (i, j)) (fun i : a => (i, j))
  have hsum : (∑ j : b, block j).PosSemidef := by
    classical
    refine Finset.induction_on (s := Finset.univ) ?_ ?_
    · simpa using (Matrix.PosSemidef.zero : (0 : CMatrix a).PosSemidef)
    · intro j s hjs hs
      simpa [Finset.sum_insert hjs, block] using
        (hM.submatrix (fun i : a => (i, j))).add hs
  convert hsum using 1
  ext i i'
  simp [partialTraceB, block, Matrix.sum_apply]



/-- The classical projector |x><x| = Matrix.single x x 1 is positive semidefinite. -/
theorem posSemidef_single [Fintype a] [DecidableEq a] (x : a) :
    Matrix.PosSemidef (Matrix.single x x (1 : ℂ)) := by
  rw [← Matrix.diagonal_single x (1 : ℂ)]
  exact Matrix.PosSemidef.diagonal fun y => by
    by_cases h : y = x <;> simp [Pi.single_apply, h]









/-- A matrix unit on a product index is a Kronecker product of matrix units. -/
theorem single_prod_eq_kronecker_single [DecidableEq a] [DecidableEq b]
    (i i' : a) (j j' : b) :
    Matrix.single (i, j) (i', j') (1 : Complex) =
      Matrix.kronecker (Matrix.single i i' (1 : Complex))
        (Matrix.single j j' (1 : Complex)) := by
  ext x y
  cases x with
  | mk x1 x2 =>
    cases y with
    | mk y1 y2 =>
      by_cases hi : i = x1 <;> by_cases hj : j = x2 <;>
        by_cases hi' : i' = y1 <;> by_cases hj' : j' = y2 <;>
        simp [Matrix.single, Matrix.kronecker, Matrix.kroneckerMap_apply,
          Prod.ext_iff, hi, hj, hi', hj']

/-- Trace of a diagonal matrix unit. -/
theorem trace_single_one [Fintype a] [DecidableEq a] (i i' : a) :
    (Matrix.single i i' (1 : Complex)).trace = if i = i' then 1 else 0 := by
  by_cases h : i = i'
  · subst h
    simp [Matrix.trace, Matrix.single]
  · have hzero : forall x : a, Matrix.single i i' (1 : Complex) x x = 0 := by
      intro x
      by_cases hx : i = x
      · subst hx
        have hne : i' ≠ i := by
          intro h'
          exact h h'.symm
        simp [Matrix.single, hne]
      · simp [Matrix.single, hx]
    rw [Matrix.trace]
    simp [h]

/-- Delta collapse for the trace of product-index matrix units. -/
theorem sum_delta_trace [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (X : CMatrix (Prod a b)) :
    (∑ ab : Prod a b, ∑ ab' : Prod a b,
      X ab ab' * ((if ab.1 = ab'.1 then (1 : Complex) else 0) *
        (if ab.2 = ab'.2 then (1 : Complex) else 0))) = X.trace := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl ?_
  intro ab _
  calc
    (∑ ab' : Prod a b,
      X ab ab' * ((if ab.1 = ab'.1 then (1 : Complex) else 0) *
        (if ab.2 = ab'.2 then (1 : Complex) else 0))) =
        X ab ab * ((if ab.1 = ab.1 then (1 : Complex) else 0) *
          (if ab.2 = ab.2 then (1 : Complex) else 0)) := by
      refine Finset.sum_eq_single ab ?_ ?_
      · intro ab' _ hne
        by_cases h1 : ab.1 = ab'.1
        · by_cases h2 : ab.2 = ab'.2
          · exact False.elim (hne (Prod.ext h1.symm h2.symm))
          · simp [h1, h2]
        · simp [h1]
      · intro hnot
        simp at hnot
    _ = X ab ab := by
      simp

end

end QIT


