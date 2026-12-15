-- Prove2me | Theorems.hex_fc.hex_dd.Thm_LangtonsAnt_mvs_layers
-- name    : LangtonsAnt.mvs_layers
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:08.47075+00:00
-- url     : https://prove2.me/theorems/fcdd39d3-5f7a-5e2a-b3ad-cd8dcde83a2b
-- title:
--   Agreement of stacked cell displacement with `moveBy`
-- statement:
--   Let $\nu : \mathbb{N} \to \mathbb{N}$ be an assignment of stretch counts and $cs : \mathrm{List}\; \mathrm{Spec}$ be a stretch list whose instantiated stack satisfies $\mathrm{Stacked}\; (\mathrm{layers}\; \nu\; cs)$. Then for every cell $z \in \mathbb{Z}^2$, the iterated layer displacement `mvs (layers ν cs) z` equals the flat executable displacement `moveBy ν cs z` (which tests each stretch's seam directly against the original cell $z$):
--
--   $$\mathrm{Stacked}\; (\mathrm{layers}\; \nu\; cs) \implies \forall z \in \mathbb{Z}^2,\; \mathrm{mvs}\; (\mathrm{layers}\; \nu\; cs)\; z = \mathrm{moveBy}\; \nu\; cs\; z.$$
--
--   This identity connects the semantic composition of layer maps to the explicit affine displacement formula used to define parametric families and visited-cell entries.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.mvs_layers` in module `LangtonsAnt.CheckerMany` (lines 487–494).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/CheckerMany.lean#L487-L494

import Definitions.hex_35.hex_f6.Def_LangtonsAnt_CheckerMany
open LangtonsAnt

theorem LangtonsAnt.mvs_layers (ν : Nat → Nat) : ∀ {cs : List Spec}, Stacked (layers ν cs) →
    ∀ z, mvs (layers ν cs) z = moveBy ν cs z := by sorry
