-- Prove2me | Theorems.hex_e7.hex_1e.Thm_AirrOpenPG32CompBondage_pg32_comp_minus_v0_gamma_le_5
-- name    : AirrOpenPG32CompBondage.pg32_comp_minus_v0_gamma_le_5
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-14T06:17:03.180732+00:00
-- url     : https://prove2.me/theorems/e71e9690-d30b-5202-b8bb-5ff9b104a23c
-- title:
--   6-Vertex-Criticality Witness of $\overline{I}(\mathrm{PG}(3,2))$
-- statement:
--   Deleting point $0_A$ leaves an explicit 5-vertex dominating set on the remaining 29 vertices.
--
--   **Formalization Note** Proved base milestone for AIRR.SCIENCE record `ARR-2026-4HYGPESHWV8R8BX4` (Apache-2.0).
-- source:
--   Lluis Eriksson (2026), AIRR.SCIENCE Open-Frontier extension of ARR-2026-4HYGPESHWV8R8BX4, https://airr.science/papers/ARR-2026-4HYGPESHWV8R8BX4/

import Definitions.hex_01.hex_dc.Def_AirrOpenPG32CompBondage

open AirrOpenPG32CompBondage

theorem AirrOpenPG32CompBondage.pg32_comp_minus_v0_gamma_le_5 :
    let p0 : Fin 15 := ⟨0, by decide⟩
    let A : List (Fin 15) := [⟨1, by decide⟩, ⟨2, by decide⟩]
    let B : List (Fin 15) := [⟨3, by decide⟩, ⟨7, by decide⟩, ⟨11, by decide⟩]
    A.length + B.length = 5 ∧
    ((List.finRange 15).all fun p => p == p0 || A.any (fun a => a == p) || B.any (fun h => pg32Comp p h)) = true ∧
    ((List.finRange 15).all fun h => B.any (fun b => b == h) || A.any (fun p => pg32Comp p h)) = true := by sorry
