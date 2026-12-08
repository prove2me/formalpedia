-- Prove2me | Theorems.hex_de.hex_11.Thm_SkewTournamentSNFCore_skew_conf_order_div4
-- name    : SkewTournamentSNFCore.skew_conf_order_div4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:55:38.606486+00:00
-- url     : https://prove2.me/theorems/de11af81-1ba9-5771-83f2-09922ce78fd6
-- title:
--   Skew conf order div4: 8. Skew-conference order q + 1 = 4k + 4 is divisible by 4 when q = 4k + 3
-- statement:
--   8. Skew-conference order q + 1 = 4k + 4 is divisible by 4 when q = 4k + 3
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SkewTournamentSNFCore.skew_conf_order_div4` from `src/lean/SkewTournamentSNFCore.lean` (`ARR-2026-2EJ28NFYBT9C698N`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Symplectic Smith Normal Forms of Skew-Adjacency Matrices and Tournaments: Odd-Pfaffian Rigidity, Transitive-Module Parity Collapse, and Paley", AIRR.SCIENCE record ARR-2026-2EJ28NFYBT9C698N, https://airr.science/papers/ARR-2026-2EJ28NFYBT9C698N/ â€” src/lean/SkewTournamentSNFCore.lean#L39-L39

theorem SkewTournamentSNFCore.skew_conf_order_div4 (k : Nat) : (4 * k + 3 + 1) % 4 = 0 := by sorry
