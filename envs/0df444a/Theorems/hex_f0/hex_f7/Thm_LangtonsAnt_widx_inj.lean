-- Prove2me | Theorems.hex_f0.hex_f7.Thm_LangtonsAnt_widx_inj
-- name    : LangtonsAnt.widx_inj
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:43.530681+00:00
-- url     : https://prove2.me/theorems/f0f7046e-0277-5614-b383-df59540cad83
-- title:
--   Injectivity of cell indexing in the $512 \times 512$ byte window
-- statement:
--   Let $o, z, p : \mathrm{Cell}$ and $i, j \in \mathbb{N}$. If $z$ and $p$ lie in the $512 \times 512$ window anchored at corner $o$ with flat indices $\mathrm{widx}\;o\;z = \mathrm{some}\;j$ and $\mathrm{widx}\;o\;p = \mathrm{some}\;i$, then
--
--   $$i = j \iff z = p.$$
--
--   This establishes that distinct cells within the $512 \times 512$ window map to distinct byte offsets.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 64–83).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L64-L83

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.widx_inj {o z p : Cell} {i j : Nat} (hz : widx o z = some j) (hp : widx o p = some i) :
    i = j ↔ z = p := by sorry
