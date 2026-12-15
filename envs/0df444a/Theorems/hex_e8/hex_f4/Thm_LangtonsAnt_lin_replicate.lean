-- Prove2me | Theorems.hex_e8.hex_f4.Thm_LangtonsAnt_lin_replicate
-- name    : LangtonsAnt.lin_replicate
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:27.589638+00:00
-- url     : https://prove2.me/theorems/e8f47540-6386-54ae-8744-ad21bb588474
-- title:
--   Vanishing of linear evaluation on replicated zero vectors
-- statement:
--   For every parameter assignment $\nu : \mathbb{N} \to \mathbb{N}$ and all $k, i \in \mathbb{N}$, evaluating `lin ν i` on the list of $k$ zero vectors `(0, 0)` produces $(0, 0)$:
--
--   $$\mathrm{lin}\; \nu\; i\; (\mathrm{List.replicate}\; k\; \langle 0, 0 \rangle) = \langle 0, 0 \rangle.$$
--
--   This supplies the base case when converting an empty stretch list into a $k$-parameter box representation.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.lin_replicate` in module `LangtonsAnt.CoverBox` (lines 258–263).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverBox.lean#L258-L263

import Definitions.hex_4e.hex_0d.Def_LangtonsAnt_CoverBox
open LangtonsAnt

theorem LangtonsAnt.lin_replicate (ν : Nat → Nat) : ∀ (k i : Nat), lin ν i (List.replicate k ⟨0, 0⟩) = ⟨0, 0⟩ := by sorry
