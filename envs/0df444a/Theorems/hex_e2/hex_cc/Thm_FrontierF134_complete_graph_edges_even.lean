-- Prove2me | Theorems.hex_e2.hex_cc.Thm_FrontierF134_complete_graph_edges_even
-- name    : FrontierF134.complete_graph_edges_even
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T23:21:49.335206+00:00
-- url     : https://prove2.me/theorems/e2cc3d14-34d8-5361-a433-532fde10b8d2
-- title:
--   Complete graph edges even: 16. Incident matrix handshake count for K_n line/Johnson correspondence: 2*N = n*(n - 1)
-- statement:
--   16. Incident matrix handshake count for K_n line/Johnson correspondence: 2*N = n*(n - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF134.complete_graph_edges_even` from `src/lean/SRGDiameter2SNFCore.lean` (`ARR-2026-4BTGFG2K4080NAPK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Strongly Regular Diameter-2 Families: Four-Operator Solution of Cocktail Party Graphs CP(n), Distance Classification of Johnson J", AIRR.SCIENCE record ARR-2026-4BTGFG2K4080NAPK, https://airr.science/papers/ARR-2026-4BTGFG2K4080NAPK/ â€” src/lean/SRGDiameter2SNFCore.lean#L101-L113

theorem FrontierF134.complete_graph_edges_even (n : Nat) :
    2 ∣ n * (n - 1) := by sorry
