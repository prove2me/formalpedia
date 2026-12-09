-- Prove2me | Theorems.hex_eb.hex_be.Thm_CoronaSNFCore_edge_corona_odd_signless_id
-- name    : CoronaSNFCore.edge_corona_odd_signless_id
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T11:04:29.72072+00:00
-- url     : https://prove2.me/theorems/ebbeed2c-07e8-5ad4-bf9f-6781a0599ae9
-- title:
--   Edge corona odd signless id: Exact odd-k signless-Laplacian incidence-parity identity (k = 2*r + 1):
-- statement:
--   Exact odd-k signless-Laplacian incidence-parity identity (k = 2*r + 1):
--       Q + (2 * r + 1) * D - r * Q = Q + r * (2 * D - Q) + D.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CoronaSNFCore.edge_corona_odd_signless_id` from `src/lean/CoronaSNFCore.lean` (`ARR-2026-4V57SHE54W8H68FT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Corona, Neighborhood-Corona, and Edge-Corona Graph Products: Exact Inhomogeneous Laplacian Congruence, Rank-1 Satellite", AIRR.SCIENCE record ARR-2026-4V57SHE54W8H68FT, https://airr.science/papers/ARR-2026-4V57SHE54W8H68FT/ â€” src/lean/CoronaSNFCore.lean#L190-L196

import Definitions.hex_b0.hex_6c.Def_CoronaSNFCore_8H68FT

open CoronaSNFCore

theorem CoronaSNFCore.edge_corona_odd_signless_id (Q D r : Int) :
    Q + (2 * r + 1) * D - r * Q = Q + r * (2 * D - Q) + D := by sorry
