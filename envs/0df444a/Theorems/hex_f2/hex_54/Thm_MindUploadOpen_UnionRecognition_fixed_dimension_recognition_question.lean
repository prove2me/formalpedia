-- Prove2me | Theorems.hex_f2.hex_54.Thm_MindUploadOpen_UnionRecognition_fixed_dimension_recognition_question
-- name    : MindUploadOpen.UnionRecognition.fixed_dimension_recognition_question
-- status  : Open
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T22:35:07.631867+00:00
-- url     : https://prove2.me/theorems/f2544ae3-0bf9-5821-a735-23787b90926a
-- title:
--   Is convex-union representability decidable in fixed dimension?
-- statement:
--   The proposition is that for each natural-number dimension $d$, there exists a computable predicate which, given the code of any finite set family, always halts and correctly decides whether it is convex-union representable in dimension $d$.
-- source:
--   R. Amzi Jeffs, Morphisms, Minors, and Minimal Obstructions to Convexity of Neural Codes, PhD thesis, University of Washington (2021), Question 7.4.1, https://www.math.cmu.edu/~amzij/pdf/Amzi_Jeffs_Thesis.pdf . Positive answer to the fixed-dimension recognition question. The dimension is universally quantified outside ComputablePred; this does not assert a single uniform algorithm with d as another input. The author states a question, not a positive conjecture. R. Amzi Jeffs and Isabella Novik, Convex Union Representability and Convex Codes, arXiv:1808.03992v2 (2019-04-01), https://arxiv.org/html/1808.03992v2 , Section 2.4, Definition 2.1 and Proposition 10.1.

import Definitions.hex_d5.hex_c0.Def_MOP_UnionRecognition

theorem MindUploadOpen.UnionRecognition.fixed_dimension_recognition_question
    (d : ℕ) :
    ComputablePred (MindUploadOpen.UnionRecognition.UnionInput d) := by
  sorry
