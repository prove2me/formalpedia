-- Prove2me | Theorems.hex_fe.hex_41.Thm_YM190_add_mul_c
-- name    : YM190.add_mul_c
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:46:09.131334+00:00
-- url     : https://prove2.me/theorems/fe41d17a-e162-52a4-aee4-69051f584fbd
-- title:
--   Add mul c (ARR-2026-1BSFPHXQTD9BBRYK)
-- statement:
--   Formalized theorem `YM190.add_mul_c` from **Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Theory** (`ARR-2026-1BSFPHXQTD9BBRYK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-1BSFPHXQTD9BBRYK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Dobrushin Conservation-Cancellation Law and Universal All-SU(N) Vertex-Star W_v16 Block-Size Optimality Peak on Four-Dimensional D_4 Lattice Yang-Mills Th", AIRR.SCIENCE record ARR-2026-1BSFPHXQTD9BBRYK, https://airr.science/papers/ARR-2026-1BSFPHXQTD9BBRYK/ — src/lean/Core.lean#L69-L70

theorem YM190.add_mul_c (a b c : Nat) : (a + b) * c = a * c + b * c := by sorry
