-- Prove2me | Theorems.hex_f5.hex_3f.Thm_LangtonsAnt_boxAt_const
-- name    : LangtonsAnt.boxAt_const
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:24.340919+00:00
-- url     : https://prove2.me/theorems/f53f6e15-4206-5bc0-8335-4ffd60f6ae47
-- title:
--   Parameter independence of a constant box
-- statement:
--   Let $B : \mathrm{Box}$ satisfy `constB B = true` (every parameter direction vector of every entry in $B$ equals $(0, 0)$). Then for every parameter assignment $\nu : \mathbb{N} \to \mathbb{N}$, evaluating $B$ at $\nu$ simply returns the list of base cells:
--
--   $$\mathrm{constB}\; B = \mathrm{true} \implies \forall \nu : \mathbb{N} \to \mathbb{N},\; \mathrm{boxAt}\; B\; \nu = B.\mathrm{map}\; (\cdot.1).$$
--
--   This justifies closing a zero-variation box leaf in a covering tree with a single concrete highway search.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.boxAt_const` in module `LangtonsAnt.CoverBox` (lines 204–211).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverBox.lean#L204-L211

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
open LangtonsAnt

theorem LangtonsAnt.boxAt_const {B : Box} (h : constB B = true) (ν : Nat → Nat) : boxAt B ν = B.map (·.1) := by sorry
