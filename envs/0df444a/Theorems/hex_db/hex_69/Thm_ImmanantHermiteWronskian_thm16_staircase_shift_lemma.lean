-- Prove2me | Theorems.hex_db.hex_69.Thm_ImmanantHermiteWronskian_thm16_staircase_shift_lemma
-- name    : ImmanantHermiteWronskian.thm16_staircase_shift_lemma
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T07:30:38.180888+00:00
-- url     : https://prove2.me/theorems/db6913fc-acd8-5bca-8882-b17a914ff141
-- title:
--   Thm16 staircase shift lemma: Shifting every row index down by 1 decreases `2 * C_1(delta_r)` by `2 * c(r) = r(r+1)`
-- statement:
--   Shifting every row index down by 1 decreases `2 * C_1(delta_r)` by `2 * c(r) = r(r+1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantHermiteWronskian.thm16_staircase_shift_lemma` from `src/ImmanantHermiteWronskian.lean` (`ARR-2026-0XJ6EWWNAA8279GG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Immanant-Hermite Wronskian Duality, Weighted Calogero-Moser Convexity, and All-Weight Obstructions for Signed Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-0XJ6EWWNAA8279GG, https://airr.science/papers/ARR-2026-0XJ6EWWNAA8279GG/ — src/ImmanantHermiteWronskian.lean#L281-L306

import Definitions.hex_2c.hex_71.Def_ImmanantHermiteWronskian_8279GG

open ImmanantHermiteWronskian

theorem ImmanantHermiteWronskian.thm16_staircase_shift_lemma (i r : Nat) :
    twoStaircaseC1.twoStaircaseC1_shifted i r =
      twoStaircaseC1.twoStaircaseC1_shifted 0 r - (i : Int) * ((r : Int) * ((r : Int) + 1)) := by sorry
