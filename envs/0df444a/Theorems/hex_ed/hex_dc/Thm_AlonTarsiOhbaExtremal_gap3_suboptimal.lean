-- Prove2me | Theorems.hex_ed.hex_dc.Thm_AlonTarsiOhbaExtremal_gap3_suboptimal
-- name    : AlonTarsiOhbaExtremal.gap3_suboptimal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:45:57.479407+00:00
-- url     : https://prove2.me/theorems/eddc580f-164a-594c-8479-61ea92567f66
-- title:
--   Gap3 suboptimal: Helper: if `S >= 2 * b + 3`, then `4 * b * (S - b) + 9 <= S * S`, so `b*(S-b)/2 <= S^2/8 - 1`
-- statement:
--   Helper: if `S >= 2 * b + 3`, then `4 * b * (S - b) + 9 <= S * S`, so `b*(S-b)/2 <= S^2/8 - 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AlonTarsiOhbaExtremal.gap3_suboptimal` from `lean/AlonTarsiOhbaSharp.lean` (`ARR-2026-041XT6CP8F9NR86C`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Resolution of Sikora's Extremal Question, the Exact Double-Odd-Edge Dixon Identity and 3-Chromatic Extremal Theorem, and Complete Tripartite Alon-Tarsi", AIRR.SCIENCE record ARR-2026-041XT6CP8F9NR86C, https://airr.science/papers/ARR-2026-041XT6CP8F9NR86C/ (DOI: 10.5281/zenodo.24731757) — lean/AlonTarsiOhbaSharp.lean#L759-L777

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C

open AlonTarsiOhbaExtremal

theorem AlonTarsiOhbaExtremal.gap3_suboptimal (S b : Nat) (hgap : 2 * b + 3 ≤ S) :
    (b * (S - b)) / 2 ≤ (S * S) / 8 - 1 := by sorry
