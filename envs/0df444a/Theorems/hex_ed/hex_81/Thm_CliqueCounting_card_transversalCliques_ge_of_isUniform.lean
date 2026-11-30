-- Prove2me | Theorems.hex_ed.hex_81.Thm_CliqueCounting_card_transversalCliques_ge_of_isUniform
-- name    : CliqueCounting.card_transversalCliques_ge_of_isUniform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:08:20.304479+00:00
-- url     : https://prove2.me/theorems/ed8129e6-6df9-44ab-88aa-88947313b20a
-- title:
--   Clique Counting: card transversal Cliques ge of is Uniform
-- statement:
--   **Clique counting lemma, uniform form.** If every pair of distinct parts is `ε`-uniform with
--   edge density at least `d + ε`, and `2 r ε ≤ d ^ (r - 1)`, then at least
--   `d ^ (r choose 2) / 2 ^ r` of the tuples in `∏ i, s i` are cliques.
--
--   Source: https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueCounting.lean#L229-L245
-- source:
--   https://github.com/jtraverso/graph-removal-lemma/blob/589cf03ef1e4c80ea8cdd6be77778232c62dd37c/StabilityLib/CliqueCounting.lean#L229-L245

module
public import Mathlib
public import Definitions.hex_16.hex_50.Def_StabilityLib_CliqueCounting
set_option autoImplicit true
@[expose] public section
public section
open Finset Fintype SimpleGraph
open CliqueCounting
variable {α : Type*} (G : SimpleGraph α) [DecidableRel G.Adj]

theorem CliqueCounting.card_transversalCliques_ge_of_isUniform {r : ℕ} (s : Fin r → Finset α) {ε d : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (hεd : 2 * r * ε ≤ d ^ (r - 1))
    (hu : ∀ i j, i ≠ j → G.IsUniform ε (s i) (s j))
    (hdens : ∀ i j, i ≠ j → d + ε ≤ G.edgeDensity (s i) (s j)) :
    d ^ r.choose 2 / 2 ^ r * ∏ i, (#(s i) : ℝ) ≤
      #{x ∈ Fintype.piFinset s | ∀ i j, i ≠ j → G.Adj (x i) (x j)} := by sorry
