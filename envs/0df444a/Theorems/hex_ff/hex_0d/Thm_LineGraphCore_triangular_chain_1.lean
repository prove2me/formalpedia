-- Prove2me | Theorems.hex_ff.hex_0d.Thm_LineGraphCore_triangular_chain_1
-- name    : LineGraphCore.triangular_chain_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T19:29:57.860884+00:00
-- url     : https://prove2.me/theorems/ff0d61c8-9e61-5197-bd81-198a39a057ba
-- title:
--   Triangular chain 1: 3. Triangular graph T(n) divisibility chains:
-- statement:
--   3. Triangular graph T(n) divisibility chains:
--       Odd n >= 5: 2 | 2*(n - 4) | 2*(n - 2)*(n - 4).
--       Even n >= 6: 2 | 2*(n - 4) | (n - 2)*(n - 4) (since 2 | n - 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LineGraphCore.triangular_chain_1` from `src/lean/LineGraphAdjacencyCore.lean` (`ARR-2026-7J8Y4Q5ZDH9S2VC6`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Line-Graph Adjacency Smith Normal Forms: Odd-Prime Sylvester Duality with Q(G) - 2 I_N, Exact F2-Rank Parity Law, Triangular and Rook Graph Classifica", AIRR.SCIENCE record ARR-2026-7J8Y4Q5ZDH9S2VC6, https://airr.science/papers/ARR-2026-7J8Y4Q5ZDH9S2VC6/ â€” src/lean/LineGraphAdjacencyCore.lean#L65-L70

theorem LineGraphCore.triangular_chain_1 (n : Nat) :
    2 ∣ 2 * (n - 4) := by sorry
