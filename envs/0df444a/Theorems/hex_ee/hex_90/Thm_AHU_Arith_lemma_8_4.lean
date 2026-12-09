-- Prove2me | Theorems.hex_ee.hex_90.Thm_AHU_Arith_lemma_8_4
-- name    : AHU.Arith.lemma_8_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:13.574515+00:00
-- url     : https://prove2.me/theorems/ee900e5b-4600-53e6-ad9a-0301fdc5980e
-- title:
--   Lemma 8.4 — in Algorithm 8.6, a0·x_i + a1·y_i = a_i
-- statement:
--   In Algorithm 8.6, for every index $i\ge0$ the algorithm reaches, $a_0x_i+a_1y_i=a_i$ (8.23).
--
--   Differences from the source:
--   - generalization: positive integers a_0, a_1 (the input of Algorithm 8.6) → an arbitrary Euclidean domain; reason: integers and polynomials over a field (to which §8.8 carries over, p. 303) are Euclidean domains; the positive-integer case is an instance
--   - generalization: the indices i ≥ 0 computed by Algorithm 8.6 (i ≤ k) → every i such that a_j ≠ 0 for 1 ≤ j < i (also i = k + 1); reason: the hypothesis holds for every i ≤ k, so the book's range is included
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Lemma 8.4, p. 302

import Mathlib
import Definitions.hex_fe.hex_88.Def_AHU_Arith_remSeq
import Definitions.hex_96.hex_40.Def_AHU_Arith_bezX

namespace AHU.Arith

/-- Lemma 8.4 (p. 302), Aho, Hopcroft & Ullman (1974): in Algorithm 8.6, `a₀ x_i + a₁ y_i = a_i`
(8.23) for every index `i` the algorithm reaches (every `i` such that `a_j ≠ 0` for
`1 ≤ j < i`).  Stated over an arbitrary Euclidean domain (integers in §8.8, polynomials over a
field in §8.9). -/
theorem lemma_8_4 {R : Type*} [EuclideanDomain R] (a₀ a₁ : R) (i : ℕ)
    (hi : ∀ j : ℕ, 1 ≤ j → j < i → remSeq a₀ a₁ j ≠ 0) :
    a₀ * bezX a₀ a₁ i + a₁ * bezY a₀ a₁ i = remSeq a₀ a₁ i := by sorry

end AHU.Arith
