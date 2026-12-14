-- Prove2me | Theorems.hex_e7.hex_c0.Thm_AirrOpenPG32CompBondage_pg32_comp_regular_8
-- name    : AirrOpenPG32CompBondage.pg32_comp_regular_8
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-14T06:16:32.067638+00:00
-- url     : https://prove2.me/theorems/e7c0717a-b3be-5b05-9cf5-686f6ec32f3b
-- title:
--   8-Regularity of $\overline{I}(\mathrm{PG}(3,2))$
-- statement:
--   Every point and hyperplane of $\overline{I}(\mathrm{PG}(3,2))$ has exact degree $8$ ($120$ edges total).
--
--   **Formalization Note** Proved base milestone for AIRR.SCIENCE record `ARR-2026-4HYGPESHWV8R8BX4` (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE Open-Frontier extension of ARR-2026-4HYGPESHWV8R8BX4, https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/

import Definitions.hex_01.hex_dc.Def_AirrOpenPG32CompBondage

open AirrOpenPG32CompBondage

theorem AirrOpenPG32CompBondage.pg32_comp_regular_8 :
    (∀ p : Fin 15, degPoint p = 8) ∧ (∀ h : Fin 15, degHyp h = 8) := by sorry
