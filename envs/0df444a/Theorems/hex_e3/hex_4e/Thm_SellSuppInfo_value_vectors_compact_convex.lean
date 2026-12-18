-- Prove2me | Theorems.hex_e3.hex_4e.Thm_SellSuppInfo_value_vectors_compact_convex
-- name    : SellSuppInfo.value_vectors_compact_convex
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:09:32.318071+00:00
-- url     : https://prove2.me/theorems/e34e0936-48f8-5624-861e-ae7fbc4190ed
-- title:
--   Compactness and convexity of the attainable value vectors
-- statement:
--   Fix a finite indexed family of private signals $(\pi_i)_{i\in I}$. Their jointly attainable supplemental values form a compact convex subset of $\mathbb R^I$, namely $$\{(V(\sigma\mid\pi_i))_{i\in I}:\sigma\in\Pi\}.$$ Compactness underlies both minimization problems in the paper. The two-coordinate convexity statement is Lemma 3.
-- source:
--   Skënderaj, Selling Supplemental Information, https://arxiv.org/pdf/2511.14103v3, proof of Lemma 1, pp. 32–33, eq. (18), and proof of Lemma 3, pp. 41–43. The simultaneous splitting argument extends to any finite family.

import Definitions.hex_58.hex_83.Def_SellSuppInfo_Model
open SellSuppInfo Set

theorem SellSuppInfo.value_vectors_compact_convex {Ω A ι : Type*} [Fintype Ω] [Fintype A]
    [Fintype ι] (D : DecisionProblem Ω A) (π : ι → Signal Ω) :
    IsCompact (range (fun σ : Signal Ω => fun i => V D σ (π i))) ∧
    Convex ℝ (range (fun σ : Signal Ω => fun i => V D σ (π i))) := by sorry
