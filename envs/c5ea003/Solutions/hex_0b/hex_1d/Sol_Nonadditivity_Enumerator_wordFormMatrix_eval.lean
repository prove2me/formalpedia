-- Prove2me | solution 1 for Nonadditivity.Enumerator.wordFormMatrix_eval
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-05T02:16:54.558738+00:00
-- url     : https://prove2.me/submissions/21087587-8278-4627-bbce-a1477f1d5c5c

import Definitions.hex_7a.hex_94.Def_CapacityGap_Enumerator
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic

/-! # Hamming weight enumerators with two disjoint information sets

In the moment expansion, rows lie in a code of length `2*b` over `𝔽_p`.
Restriction to either of two disjoint coordinate bases parametrizes the code.
We construct the two information sets using opposite echelon orders. The
weighted counting argument also applies to nonlinear codes with these bijections.
-/

open Nonadditivity
open Nonadditivity.Enumerator

open scoped BigOperators

variable {ι α M : Type*} [Fintype ι] [Fintype α] [Fintype M]










variable {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]

theorem solution (x y : ι → K) :
    (wordFormMatrix ι K).toBilin' x y =
      ∑ i, ∑ j, if i < j then x i * y j - x j * y i else 0 := by
  classical
  have hentry (i j : ι) : x i * wordFormMatrix ι K i j * y j =
      (if i < j then x i * y j else 0) - (if j < i then x i * y j else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [wordFormMatrix, h, not_lt_of_gt h]
    · simp [wordFormMatrix]
    · simp [wordFormMatrix, h, not_lt_of_gt h]
  have hflip : (∑ i, ∑ j, if j < i then x i * y j else 0) =
      ∑ i, ∑ j, if i < j then x j * y i else 0 := Finset.sum_comm
  simp_rw [Matrix.toBilin'_apply, hentry, Finset.sum_sub_distrib]
  rw [hflip, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
