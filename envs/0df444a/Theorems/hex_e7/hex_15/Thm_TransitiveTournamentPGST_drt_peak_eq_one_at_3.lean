-- Prove2me | Theorems.hex_e7.hex_15.Thm_TransitiveTournamentPGST_drt_peak_eq_one_at_3
-- name    : TransitiveTournamentPGST.drt_peak_eq_one_at_3
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:19:10.778701+00:00
-- url     : https://prove2.me/theorems/e71585e0-3ebf-5adb-9b81-766bbb9417f1
-- title:
--   Drt peak eq one at 3: Theorem 5.1 (Doubly Regular & Paley Tournament Peak Transfer Dichotomy):
-- statement:
--   Theorem 5.1 (Doubly Regular & Paley Tournament Peak Transfer Dichotomy):
--       The exact peak transfer (1 + sqrt(n + 1)) / n equals 1 iff n = 3,
--       and is strictly < 1 for every n >= 4 (cleared of radicals: n + 1 < (n - 1)^2 iff n >= 4).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TransitiveTournamentPGST.drt_peak_eq_one_at_3` from `lean/TransitiveTournamentPGST.lean` (`ARR-2026-16KFYS68269MTVAE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Hidden Negacyclic Symmetry and Exact Arithmetic Classification of Pretty Good State Transfer on Transitive Tournaments", AIRR.SCIENCE record ARR-2026-16KFYS68269MTVAE, https://airr.science/papers/ARR-2026-16KFYS68269MTVAE/ — lean/TransitiveTournamentPGST.lean#L439-L444

import Definitions.hex_bb.hex_e8.Def_TransitiveTournamentPGST_9MTVAE

open TransitiveTournamentPGST

theorem TransitiveTournamentPGST.drt_peak_eq_one_at_3 :
    3 + 1 = (3 - 1) * (3 - 1) := by sorry
