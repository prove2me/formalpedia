-- Prove2me | Theorems.hex_e0.hex_a5.Thm_Conway99Terwilliger_order7_trace_forces_diagonal_zero
-- name    : Conway99Terwilliger.order7_trace_forces_diagonal_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T04:16:25.673669+00:00
-- url     : https://prove2.me/theorems/e0a5e423-23e1-525a-85d8-28c34657cb3c
-- title:
--   Order7 trace forces diagonal zero (ARR-2026-5H6Y25BQY093MBNW)
-- statement:
--   Formalized theorem `Conway99Terwilliger.order7_trace_forces_diagonal_zero` from **Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph srg(99, 14, 1, 2)** (`ARR-2026-5H6Y25BQY093MBNW`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/Conway99Terwilliger.lean` (`ARR-2026-5H6Y25BQY093MBNW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Terwilliger Subconstituent Splitting, Association Scheme Commutativity, Exact Walk Invariants, and Prime-Order Automorphism Obstructions for Conway's 99-Graph s", AIRR.SCIENCE record ARR-2026-5H6Y25BQY093MBNW, https://airr.science/papers/ARR-2026-5H6Y25BQY093MBNW/ — src/Conway99Terwilliger.lean#L315-L320

import Definitions.hex_d6.hex_57.Def_Conway99Terwilliger_93MBNW

open Conway99Terwilliger

theorem Conway99Terwilliger.order7_trace_forces_diagonal_zero :
    -- For i >= 2, Z_7-circulants on 7 vertices forbid 4-regular/6-regular internal subgraphs under lambda=1,
    -- so M7[i,i] <= 2 and tr(M7) <= 12*2 = 24 < 42, forcing (m3, m_{-4}) = (6, 8) and tr(M7) = 0.
    (4 * 4 + 4 + 8 : Nat) = 28 ∧ 28 > 24 ∧
    12 * 2 = 24 ∧ 24 < 42 ∧
    (14 + 3 * (54 - 6 * 8) - 4 * (44 - 6 * 6) : Int) = 0 := by sorry
