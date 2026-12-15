-- Prove2me | Theorems.hex_ef.hex_ba.Thm_LangtonsAnt_SDrift_opp_of_oppB
-- name    : LangtonsAnt.SDrift.opp_of_oppB
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:08.080825+00:00
-- url     : https://prove2.me/theorems/efba5881-c9e4-533e-970b-4dc54f019a13
-- title:
--   Soundness of the opposite-drift test for scaled drifts
-- statement:
--   Let $a, b : \mathrm{SDrift}$ be two scaled drifts satisfying `a.oppB b = true` (meaning $a.d$ and $b.d$ have opposite coordinate signs and both period multipliers equal $1$, i.e., $a.m = b.m = 0$). Then their levelings are opposite, $\mathrm{Opp}\; a.\mathrm{lvl}\; b.\mathrm{lvl}$, i.e.:
--
--   $$\forall z \in \mathbb{Z}^2, \quad b.\mathrm{lvl}.\mathrm{lev}(z) = -a.\mathrm{lvl}.\mathrm{lev}(z).$$
--
--   This allows the multi-stretch checker to certify transparency and side conditions between oppositely oriented unit-period corridors.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.SDrift.opp_of_oppB` in module `LangtonsAnt.CheckerMany` (lines 80–93).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CheckerMany.lean#L80-L93

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
open LangtonsAnt

theorem LangtonsAnt.SDrift.opp_of_oppB {a b : SDrift} (h : a.oppB b = true) : Opp a.lvl b.lvl := by sorry
