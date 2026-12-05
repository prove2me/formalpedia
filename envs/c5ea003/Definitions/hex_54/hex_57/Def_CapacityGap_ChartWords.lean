-- Prove2me | Definitions.hex_54.hex_57.Def_CapacityGap_ChartWords
-- name    : CapacityGap_ChartWords
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-05T01:56:45.031621+00:00
-- url     : https://prove2.me/theorems/5457d5aa-9a0c-5fcf-9b1b-be97d7e28f8f
-- title:
--   The physical Fourier labels are exactly words in the list-recovery matrix domain
-- statement:
--   The physical Fourier labels are exactly words in the list-recovery matrix domain.
--
--   Encode a word by the corresponding displacement along the projected added coordinates. Coordinates at the added sites recover the label even if their restricted pairing is degenerate.
-- source:
--   https://github.com/JWang226/Non-additivity-of-Classical-Capacities/blob/54be0dc0b45f0da5f79af0d0aaecb7c20c10c030/lean/CapacityGap/ChartWords.lean

import Definitions.hex_f9.hex_d7.Def_CapacityGap_SchurProjection
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic

/-! The physical Fourier labels are exactly words in the list-recovery matrix domain. -/
noncomputable section
namespace Nonadditivity.ChartWords
open Finset RandomForm SchurProjection
open scoped Matrix Classical
variable {K I S A Q : Type*} [Field K] [Fintype I] [LinearOrder I]
  [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- Encode a word by the corresponding displacement along the projected
added coordinates. -/
def encode (J : UpperPairs I → K) (core : S ↪ I) (col : A ↪ I) : (A → K) →ₗ[K] (I → K) where
  toFun x := ∑ j, x j • projected J core (col j)
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' r x := by simp [Finset.smul_sum,smul_smul]

omit [Fintype I] in
theorem coordinate (J : UpperPairs I → K) (core : S ↪ I) (col : A ↪ I)
    (disjoint : ∀ s a, core s ≠ col a) (x : A → K) (a : A) :
    encode J core col x (col a) = x a := by
  have h (i : A) : projected J core (col i) (col a) = if a=i then 1 else 0 := by
    simp [projected,Finset.sum_apply,Pi.single_apply,col.injective.eq_iff,
      fun s => (disjoint s a).symm]
  change (∑ i, x i • projected J core (col i)) (col a) = x a
  simp [Finset.sum_apply,h,mul_ite]

omit [Fintype I] in
/-- Coordinates at the added sites recover the label even if their
restricted pairing is degenerate. -/
theorem injective (J : UpperPairs I → K) (core : S ↪ I) (col : A ↪ I)
    (disjoint : ∀ s a, core s ≠ col a) : Function.Injective (encode J core col) := by
  intro x y h
  funext a
  rw [←coordinate J core col disjoint x a,←coordinate J core col disjoint y a,h]



omit [DecidableEq A] in
theorem residual_support (J : UpperPairs I → K) (core : S ↪ I) (col : A ↪ I)
    (hi : IsUnit ((ChartCore.matrix J).submatrix core core).det) :
    LinearMap.range (encode J core col) ≤ (ChartCore.matrix J).toBilin'.orthogonal (coreSpan core) := by
  rintro _ ⟨x,rfl⟩
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (projected_mem J core hi (col j)))



end Nonadditivity.ChartWords


