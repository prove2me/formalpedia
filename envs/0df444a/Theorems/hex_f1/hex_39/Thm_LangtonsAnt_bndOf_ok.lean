-- Prove2me | Theorems.hex_f1.hex_39.Thm_LangtonsAnt_bndOf_ok
-- name    : LangtonsAnt.bndOf_ok
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:54.868426+00:00
-- url     : https://prove2.me/theorems/f1394bed-a29b-5293-aaca-a93bec3adeb6
-- title:
--   Validity of the computed diagonal black-cell bound for a checker state
-- statement:
--   For every computable state $c : \mathrm{CSt}$, the diagonal bound $\mathrm{bndOf}\;c$ computed by folding $\mathrm{Bound.incl}$ over $c.\mathrm{black}$ starting from $\mathrm{Bound.of}\;c.\mathrm{pos}$ bounds all black cells of $c.\mathrm{abs}$:
--
--   $$\mathrm{Bnd}\;(\mathrm{bndOf}\;c)\;c.\mathrm{abs}.$$
--
--   This initializes a sound diagonal-level bound whenever a windowed highway search or walk begins from a hash-set state.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.Fast` (lines 872–876).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Fast.lean#L872-L876

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast
open LangtonsAnt

theorem LangtonsAnt.bndOf_ok (c : CSt) : Bnd (bndOf c) c.abs := by sorry
