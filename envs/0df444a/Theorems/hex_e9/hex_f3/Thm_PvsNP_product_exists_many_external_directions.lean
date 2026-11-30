-- Prove2me | Theorems.hex_e9.hex_f3.Thm_PvsNP_product_exists_many_external_directions
-- name    : PvsNP.product_exists_many_external_directions
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T06:25:31.767075+00:00
-- url     : https://prove2.me/theorems/e9f38f3c-93cd-4978-8f9d-360c17f759f8
-- title:
--   A small set inside a product has a point with many external coordinate changes
-- statement:
--   In a finite product of possibly different alphabets, let S be nonempty and consider an ambient set with at least w admissible values along each one-coordinate fiber through S, where w > 1. Some point of S can leave S while staying in the ambient set by changing just one coordinate in at least n minus floor(log base w of |S|) distinct coordinates.
-- source:
--   Finite-product version of the single-coordinate neighborhood counting used in sensitivity arguments.

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem PvsNP.product_exists_many_external_directions (n width : ℕ) (Alphabet : Fin n → Type)
    [∀ i, Fintype (Alphabet i)] [∀ i, DecidableEq (Alphabet i)]
    (inside ambient : Finset (∀ i, Alphabet i)) (nonempty : inside.Nonempty)
    (widthLower : 1 < width)
    (largeFibers : ∀ x ∈ inside, ∀ i : Fin n,
      width ≤ (Finset.univ.filter fun value : Alphabet i =>
        Function.update x i value ∈ ambient).card) :
    ∃ x ∈ inside, n - Nat.log width inside.card ≤
      (Finset.univ.filter fun i : Fin n => ∃ value : Alphabet i,
        value ≠ x i ∧ Function.update x i value ∈ ambient \ inside).card := by sorry
