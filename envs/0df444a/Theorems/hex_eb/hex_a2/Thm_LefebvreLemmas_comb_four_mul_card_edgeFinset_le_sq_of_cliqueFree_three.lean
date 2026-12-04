-- Prove2me | Theorems.hex_eb.hex_a2.Thm_LefebvreLemmas_comb_four_mul_card_edgeFinset_le_sq_of_cliqueFree_three
-- name    : LefebvreLemmas.comb_four_mul_card_edgeFinset_le_sq_of_cliqueFree_three
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:32:04.855338+00:00
-- url     : https://prove2.me/theorems/eba203e7-9e33-5440-a4c1-ed4b9d7aac49
-- title:
--   Mantel triangle free
-- statement:
--   (Mantel) A triangle-free simple graph on $n$ vertices has at most $n^2/4$ edges: $4|E(G)| \le n^2$.
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Original; folklore
--   Classical: W. Mantel, Problem 28, Wiskundige Opgaven 10 (1907).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem comb_four_mul_card_edgeFinset_le_sq_of_cliqueFree_three (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 3) :
    4 * G.edgeFinset.card ≤ n ^ 2 := by sorry
end LefebvreLemmas
