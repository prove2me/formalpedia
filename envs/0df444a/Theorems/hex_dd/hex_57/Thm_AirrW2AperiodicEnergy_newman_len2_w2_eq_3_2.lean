-- Prove2me | Theorems.hex_dd.hex_57.Thm_AirrW2AperiodicEnergy_newman_len2_w2_eq_3_2
-- name    : AirrW2AperiodicEnergy.newman_len2_w2_eq_3_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-18T18:21:01.27919+00:00
-- url     : https://prove2.me/theorems/dd5728e1-4905-5f20-950a-2a2cc8199317
-- title:
--   Sharp Equality $M_4 / w^2 = 3/2$ at $n = w = 2$
-- statement:
--   The Newman word $(1,1)$ attains exact equality $2 M_4(u) = 3 w^2$.
--
--   **Formalization Note** Proved base milestone from AIRR.SCIENCE record [`ARR-2026-4MRA5QJP1G88Z9NP`](https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/) (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE record ARR-2026-4MRA5QJP1G88Z9NP, https://airr.science/papers/ARR-2026-4MRA5QJP1G88Z9NP/

import Definitions.hex_82.hex_79.Def_AirrW2AperiodicEnergy

open AirrW2AperiodicEnergy

theorem AirrW2AperiodicEnergy.newman_len2_w2_eq_3_2 :
    ∃ u : Fin 2 → Int, IsNewmanWord u ∧ wordWeight u = 2 ∧
      2 * fourthMoment u = 3 * wordWeight u * wordWeight u := by sorry
