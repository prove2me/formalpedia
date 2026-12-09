-- Prove2me | Theorems.hex_ec.hex_03.Thm_HKOT23_FiniteDecoder_batch_word_width_bounds
-- name    : HKOT23.FiniteDecoder.batch_word_width_bounds
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T01:15:37.787605+00:00
-- url     : https://prove2.me/theorems/ec03013b-d869-50fb-b60c-42931b6b772c
-- title:
--   Uniform signed word width for the finite HKOT estimator
-- statement:
--   A width expressed in the input, walk, batch and precision parameters bounds every arithmetic quantity in the batch assembly, matrix power and maximum-score column selection.
-- source:
--   Finite tomography implementation for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib

theorem HKOT23.FiniteDecoder.batch_word_width_bounds (b h L f v : ℕ) :
    let d := 2^b
    let m := 2^h
    let M := (10*d)^L
    let S := 2^f
    let D := 5^(2*L)
    let O := 2^(f+h)
    let G := S*(2*(M*M))
    let B := (d+1)*(m*G)+O
    let P := (2*d*B)^v
    let g := f+1+2*((b+4)*L)
    let e := b+2+h+g
    let p := (1+b+e)*v
    let w := 8+6*L+f+h+b+e+2*p
    5 < 2^w ∧ M < 2^w ∧ 2*(M*M) < 2^w ∧ G+1 < 2^w ∧ 2*D ≤ 2^w ∧
    m*G < 2^w ∧ B < 2^w ∧ P < 2^w ∧ 2*((2*d)*(P*P)) < 2^w := by
  sorry
