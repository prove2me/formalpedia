-- Prove2me | Theorems.hex_e5.hex_4c.Thm_LangtonsAnt_sideChk_soundQ
-- name    : LangtonsAnt.sideChk_soundQ
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:11.636714+00:00
-- url     : https://prove2.me/theorems/e54cc78a-76bb-559f-891c-06e2cb86623e
-- title:
--   Soundness of the outer-layer side check for $q$-step crossing blocks
-- statement:
--   Let $q \in \mathbb{N}$, $b : \mathrm{Block}$, and $\tau : \mathrm{State}$ satisfy `hb : b.OkQ q τ` (section variables in scope), and let $c : \mathrm{Spec}$ be an outer stretch specification and $d : \mathrm{SDrift}$ be the crossing stretch's scaled drift. If `sideChk c d b.ps b.c'.pos = true`, then the $q$-step block satisfies `Side c.d.lvl c.s d.lvl.u q τ`:
--
--   $$\mathrm{sideChk}\; c\; d\; b.\mathrm{ps}\; b.c'.\mathrm{pos} = \mathrm{true} \implies \mathrm{Side}\; c.d.\mathrm{lvl}\; c.s\; d.\mathrm{lvl}.u\; q\; \tau.$$
--
--   That is, the block stays on one side of seam $c.s$ clear of $[c.s - 4, c.s)$ and translation by the crossing vector $d.\mathrm{lvl}.u$ preserves that side.
--
--   This verifies the outer-layer side condition required when inserting periods of an inner crossing beneath outer layers.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.sideChk_soundQ` in module `LangtonsAnt.CheckerMany` (lines 165–185).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CheckerMany.lean#L165-L185

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
open LangtonsAnt
variable {q : Nat} {b : Block} {τ : State} (hb : b.OkQ q τ)
include hb

theorem LangtonsAnt.sideChk_soundQ {c : Spec} {d : SDrift} (h : sideChk c d b.ps b.c'.pos = true) :
    Side c.d.lvl c.s d.lvl.u q τ := by sorry
