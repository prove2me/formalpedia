-- Prove2me | Theorems.hex_f9.hex_6f.Thm_LangtonsAnt_Transp_perp
-- name    : LangtonsAnt.Transp.perp
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:19.349423+00:00
-- url     : https://prove2.me/theorems/f96fe788-3c6f-5800-a9df-09b00459e935
-- title:
--   Universal transparency of a stretch layer for a perpendicular leveling
-- statement:
--   Let $L$ be a leveling, $A$ a stretch layer, and $\mathrm{lo}, \mathrm{hi} \in \mathbb{Z}$ arbitrary bounds. If $L$ and $A.L$ are perpendicular (`Perp L A.L`, meaning each leveling's level function is invariant under translation by the other's drift vector), then `Transp L lo hi A` holds: $A$ preserves $L$-levels and commutes with $L.u$-translation on $[\mathrm{lo}, \mathrm{hi})$, and moves no cell across $\mathrm{lo}$ or $\mathrm{hi}$.
--
--   This certifies that perpendicular corridors can be stacked in any order regardless of their seams.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.Transp.perp` in `LangtonsAnt.StretchMany` (lines 904–921).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L904-L921

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.Transp.perp {L : Leveling} {A : Layer} (h : Perp L A.L) (lo hi : Int) : Transp L lo hi A := by sorry
