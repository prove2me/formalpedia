-- Prove2me | Theorems.hex_f4.hex_d7.Thm_LangtonsAnt_mvs_cons
-- name    : LangtonsAnt.mvs_cons
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:19.197082+00:00
-- url     : https://prove2.me/theorems/f4d758c0-1f59-51da-9f96-1aa0360ac2c6
-- title:
--   Independent action of the outermost layer on cell positions
-- statement:
--   Let $A$ be a layer and $As$ a list of layers such that `Stacked (A :: As)` holds. Then for every cell $z \in \mathbb{Z}^2$, the stacked cell map `mvs (A :: As)` adds $A.n \cdot A.L.u$ according to the unmoved level $A.L.\mathrm{lev}(z)$:
--
--   $$\mathrm{mvs}_{A :: As}(z) = \begin{cases} \mathrm{mvs}_{As}(z) & \text{if } A.L.\mathrm{lev}(z) < A.s, \\ \mathrm{mvs}_{As}(z) + A.n \cdot A.L.u & \text{if } A.s \le A.L.\mathrm{lev}(z). \end{cases}$$
--
--   This shows that layers in a stacked stretch act independently on cell coordinates, yielding the additive formula for multi-parameter family members.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.mvs_cons` in `LangtonsAnt.StretchMany` (lines 890–900).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/StretchMany.lean#L890-L900

import Definitions.hex_cb.hex_57.Def_LangtonsAnt_StretchMany
open LangtonsAnt

theorem LangtonsAnt.mvs_cons {A : Layer} {As : List Layer} (hst : Stacked (A :: As)) (z : Cell) :
    mvs (A :: As) z = if A.L.lev z < A.s then mvs As z else mvs As z + Cell.nsmul A.n A.L.u := by sorry
