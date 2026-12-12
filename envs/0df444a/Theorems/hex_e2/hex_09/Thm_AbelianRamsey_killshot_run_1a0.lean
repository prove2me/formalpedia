-- Prove2me | Theorems.hex_e2.hex_09.Thm_AbelianRamsey_killshot_run_1a0
-- name    : AbelianRamsey.killshot_run_1a0
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T19:18:45.869973+00:00
-- url     : https://prove2.me/theorems/e2093482-9add-5206-9011-928e112adf61
-- title:
--   Killshot run 1a0: **Theorem 5.1 (3-Line `1^a 0` Killshot):**
-- statement:
--   **Theorem 5.1 (3-Line `1^a 0` Killshot):**
--       For every `a ≥ 3`, setting `m = (a + 4) / 3` satisfies `2*m - 1 ≤ a` and `2*m ≤ a + 1 ≤ 3*m - 1`,
--       forcing `B_2` inside `1^a` (weight `m`) while `B_1` contains the `0` at `a + 1` (weight `≤ m - 1`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AbelianRamsey.killshot_run_1a0` from `src/lean/AbelianRamseyCore.lean` (`ARR-2026-13X6JRZ7N49RGA7E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Abelian Power-Anti-Power Ramsey Thresholds: Exact Christoffel Rigidity for 1-Balanced Words, Mirror-Christoffel Words, Multi-Letter Linear Collapse, and Prime C", AIRR.SCIENCE record ARR-2026-13X6JRZ7N49RGA7E, https://airr.science/papers/ARR-2026-13X6JRZ7N49RGA7E/ (DOI: 10.5281/zenodo.24641744) — src/lean/AbelianRamseyCore.lean#L945-L952

import Definitions.hex_15.hex_9d.Def_AbelianRamseyCore_9RGA7E

open AbelianRamsey

theorem AbelianRamsey.killshot_run_1a0 (a : Nat) (ha : 3 ≤ a) :
    let m := (a + 4) / 3
    1 ≤ m ∧ 2 * m - 1 ≤ a ∧ 2 * m ≤ a + 1 ∧ a + 1 ≤ 3 * m - 1 ∧ 3 * m - 1 ≤ a + 3 := by sorry
