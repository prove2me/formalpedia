-- Prove2me | Theorems.hex_e7.hex_8b.Thm_syracuse_primitive_word_residual_after_190537_adjacent_swaps
-- name    : syracuse_primitive_word_residual_after_190537_adjacent_swaps
-- status  : Open
-- author  : @studer
-- created : 2026-12-08T19:36:41.017481+00:00
-- url     : https://prove2.me/theorems/e78b9167-0664-5bc2-80cb-c4c3fa271702
-- title:
--   Residual Syracuse cycle words after excluding cyclic adjacent swaps at period 190537
-- statement:
--   Keep every condition in the parent Syracuse valuation-word problem. Assume also that the word is not a rotation of an adjacent cyclic swap of the lower mechanical word at period $190537$ and total valuation $301994$. Prove that its cycle denominator does not divide its affine constant.
-- source:
--   Refinement of the cycle coordinate residual https://prove2.me/theorems/2203b68b-6f67-5806-a336-b8096581646c using the checked modular exclusion for the explicitly described adjacent swaps of its first period candidate.

import Mathlib.Data.Nat.Factorization.Basic
import Definitions.hex_86.hex_45.Def_syracuseOffsetMod

set_option autoImplicit false

theorem syracuse_primitive_word_residual_after_190537_adjacent_swaps (w : List ℕ)
    (hpositive : ∀ a ∈ w, 0 < a)
    (hlength : 7621 ≤ w.length)
    (hprimitive : ∀ d : ℕ, 0 < d → d < w.length → w.rotate d ≠ w)
    (hgap : 3 ^ w.length < 2 ^ w.sum)
    (hlow : 200 * w.sum < 317 * w.length)
    (hlowSharp : 306 * w.sum < 485 * w.length)
    (hbaselineBudget : (2 : ℕ) ^ w.sum * (2310000 : ℕ) ^ w.length ≤
      (3 * 2310000 + 1 : ℕ) ^ w.length)
    (hrotatedBaseline : ∀ d : ℕ, d < w.length →
      (2887463 : ℕ) * (2 ^ w.sum - 3 ^ w.length) ≤
        syracuseAffineConstant (w.rotate d))
    (hsparse : (w.length = 7621 ∧ w.sum = 12079) ∨ 8286 ≤ w.length)
    (hcandidate : 92011 * (50508 * w.length / 31867 + 1) < 145834 * w.length)
    (hadj : 99991 * (50508 * w.length / 31867 + 1) < 158482 * w.length)
    (htriple : 69866 * (50508 * w.length / 31867 + 1) < 110735 * w.length)
    (hlarge : 73297 * (50508 * w.length / 31867 + 1) < 116173 * w.length)
    (hcoords : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 665*a + 10946*b ∧ w.sum = 1054*a + 17349*b ∧ 2*a < 15*b ∧ 10*b < 3*a)
    (hunbalanced : ∃ i j n : ℕ, i < w.length ∧ j < w.length ∧ 0 < n ∧ n < w.length ∧
      ((w.rotate i).take n).sum + 2 ≤ ((w.rotate j).take n).sum)
    (hcoords247 : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 31867*a + 15601*b ∧ w.sum = 50508*a + 24727*b)
    (hcoords1241 : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 31867*a + 47468*b ∧ w.sum = 50508*a + 75235*b)
    (hcoords6148 : ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      w.length = 111202*a + 79335*b ∧ w.sum = 176251*a + 125743*b)
    (hnotAdjacentSwap : ¬ (∃ i d : ℕ, i < 190537 ∧
      let e := fun j : ℕ => (j+1)*301994/190537 - j*301994/190537
      let v :=
        if i = 190536 then (List.range' 1 190535).map e ++ [e 0, e 190536]
        else (List.range' 0 i).map e ++ [e (i+1), e i] ++
          (List.range' (i+2) (190537-(i+2))).map e
      w = v.rotate d)) :
    ¬(2 ^ w.sum - 3 ^ w.length) ∣ syracuseAffineConstant w := by sorry
