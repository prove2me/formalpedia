-- Prove2me | Theorems.hex_e7.hex_72.Thm_LangtonsAnt_first_cell
-- name    : LangtonsAnt.first_cell
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:52.778522+00:00
-- url     : https://prove2.me/theorems/e772e1d9-fab4-5138-98f7-1d9bd7994e1b
-- title:
--   Highway reachability from near and far first-cell checks
-- statement:
--   Assume that:
--
--   1. `blankCheck = true`,
--   2. $\forall t < P \cdot 141,\; \exists \mathrm{toks},\; \mathrm{checkNear}\; t\; \mathrm{toks} = \mathrm{true}$, and
--   3. $\forall j < P,\; \exists \mathrm{toks},\; \mathrm{checkFar}\; j\; \mathrm{toks} = \mathrm{true}$, where $P = 104$.
--
--   Let $a \in \mathbb{Z}^2$ and $t_a \in \mathbb{N}$ satisfy $\mathrm{bpos}\; t_a = a$ and $\forall t < t_a,\; \mathrm{bpos}\; t \ne a$ (so $a$ is first visited by the blank-grid ant at step $t_a$). Then:
--
--   $$\mathrm{Good}\; [a] \;\land\; \forall t \ge t_a,\; \forall b \in \mathbb{Z}^2,\; \bigl(\mathrm{run}\; t\; (\mathrm{ofCells}\; [a])\bigr).\mathrm{pos} = b \implies b \ne a \implies \mathrm{Good}\; [a, b].$$
--
--   This theorem unifies the finite near regime ($t_a < 104 \cdot 141$) and the periodic far regime ($t_a \ge 104 \cdot 141$) to discharge every first-contact branch required for the one- and two-black-cell theorems.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.first_cell` in module `LangtonsAnt.TwoCells` (lines 254–294).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/TwoCells.lean#L254-L294

import Definitions.hex_40.hex_ea.Def_LangtonsAnt_TwoCells
open LangtonsAnt

theorem LangtonsAnt.first_cell (hB : blankCheck = true)
    (hN : ∀ t, t < P * 141 → ∃ toks, checkNear t toks = true)
    (hF : ∀ j, j < P → ∃ toks, checkFar j toks = true)
    (a : Cell) (ta : Nat) (h0 : bpos ta = a) (hfirst : ∀ t, t < ta → bpos t ≠ a) :
    Good [a] ∧ ∀ t, ta ≤ t → ∀ b, (run t (ofCells [a])).pos = b → b ≠ a → Good [a, b] := by sorry
