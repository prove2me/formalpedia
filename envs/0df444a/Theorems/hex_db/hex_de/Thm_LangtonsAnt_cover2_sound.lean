-- Prove2me | Theorems.hex_db.hex_de.Thm_LangtonsAnt_cover2_sound
-- name    : LangtonsAnt.cover2_sound
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:28:37.339613+00:00
-- url     : https://prove2.me/theorems/dbdedbe7-4984-504b-bde0-6b3a85c6ba5b
-- title:
--   Soundness of two-parameter family covering via quadrant guard and slabs
-- statement:
--   Let $F : \mathrm{Fam}$ be a two-black-cell parametric family, let $l_a, l_b \in \mathbb{N}$, and let $\mathrm{toks}, \mathrm{rest} : \mathrm{List}\;\mathbb{Z}$. If `cover2 F la lb toks = some rest`, then every member `(a, b)` in the quadrant $l_a \le a,\; l_b \le b$ reaches a highway:
--
--   $$\forall a, b \in \mathbb{N},\; l_a \le a \implies l_b \le b \implies \mathrm{Good}(F.\mathrm{at}\; a\; b).$$
--
--   This settles an entire two-dimensional infinite family by combining one two-stretch guard on $a \ge l_a + \delta,\; b \ge l_b + \delta$ with finitely many one-parameter boundary slabs.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.cover2_sound` in `LangtonsAnt.CoverFamilies` (lines 630–701).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CoverFamilies.lean#L630-L701

import Definitions.hex_be.hex_f1.Def_LangtonsAnt_CoverFamilies
open LangtonsAnt

theorem LangtonsAnt.cover2_sound {F : Fam} {la lb : Nat} {toks rest : List Int}
    (h : cover2 F la lb toks = some rest) : ∀ a b, la ≤ a → lb ≤ b → Good (F.at a b) := by sorry
