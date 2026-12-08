-- Prove2me | Theorems.hex_e7.hex_f7.Thm_LineGraphCore_rook_2b_mult_sum
-- name    : LineGraphCore.rook_2b_mult_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T19:37:44.479115+00:00
-- url     : https://prove2.me/theorems/e7f735f3-b6eb-5077-ae64-725f9a552041
-- title:
--   Rook 2b mult sum: 5. Ladder Rook graph K_2 [] K_b = L(K_{2,b}) (b >= 2) multiplicity sum:
-- statement:
--   5. Ladder Rook graph K_2 [] K_b = L(K_{2,b}) (b >= 2) multiplicity sum:
--       b + 1 + (b - 1) = 2 * b.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LineGraphCore.rook_2b_mult_sum` from `src/lean/LineGraphAdjacencyCore.lean` (`ARR-2026-7J8Y4Q5ZDH9S2VC6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifica", AIRR.SCIENCE record ARR-2026-7J8Y4Q5ZDH9S2VC6, https://airr.science/papers/ARR-2026-7J8Y4Q5ZDH9S2VC6/ â€” src/lean/LineGraphAdjacencyCore.lean#L107-L111

theorem LineGraphCore.rook_2b_mult_sum (b : Nat) (hb : 2 ≤ b) :
    b + 1 + (b - 1) = 2 * b := by sorry
