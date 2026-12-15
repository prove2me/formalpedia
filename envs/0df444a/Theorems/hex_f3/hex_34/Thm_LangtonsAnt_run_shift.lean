-- Prove2me | Theorems.hex_f3.hex_34.Thm_LangtonsAnt_run_shift
-- name    : LangtonsAnt.run_shift
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:27:35.300527+00:00
-- url     : https://prove2.me/theorems/f334d141-4f24-5b40-a54a-681e446bc10c
-- title:
--   Spatial translation covariance of multi-step runs
-- statement:
--   Let $v \in \mathbb{Z}^2$ (`Cell`) be a translation vector, $n \in \mathbb{N}$ a step count, and $s : \mathrm{State}$ any state of Langton's ant. Writing $\mathrm{shift}(v, s)$ for the translated state with coloring $z \mapsto s.\mathrm{col}(z - v)$, position $s.\mathrm{pos} + v$, and heading $s.\mathrm{dir}$, multi-step evolution commutes with spatial translation:
--
--   $$\mathrm{run}(n, \mathrm{shift}(v, s)) = \mathrm{shift}(v, \mathrm{run}(n, s)).$$
--
--   This expresses the translation invariance of Langton's ant on $\mathbb{Z}^2$, enabling highway certificates and trajectory segments to be shifted to arbitrary lattice offsets.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.HighwayLemma` (lines 52–55).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/HighwayLemma.lean#L52-L55

import Definitions.hex_65.hex_d3.Def_LangtonsAnt_HighwayLemma
open LangtonsAnt

theorem LangtonsAnt.run_shift (v : Cell) (n : Nat) (s : State) : run n (shift v s) = shift v (run n s) := by sorry
