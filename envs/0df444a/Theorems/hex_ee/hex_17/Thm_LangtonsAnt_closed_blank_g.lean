-- Prove2me | Theorems.hex_ee.hex_17.Thm_LangtonsAnt_closed_blank_g
-- name    : LangtonsAnt.closed_blank_g
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:19.152114+00:00
-- url     : https://prove2.me/theorems/ee17a04c-177f-5e77-acb4-1b7d807d9b6e
-- title:
--   Depth-$3$ blank-grid closure from near and far covering obligations
-- statement:
--   Suppose three hypotheses hold:
--
--   1. $\mathrm{blankCheck} = \mathrm{true}$;
--   2. for every near time $t < P \cdot 141$ (with $P = 104$), if $\forall s < t,\; \mathrm{bpos}\;s \ne \mathrm{bpos}\;t$, then $\mathrm{Closed}\;2\;[\mathrm{bpos}\;t]\;(t + 1)$;
--   3. for every highway residue $j < P$, either $\mathrm{farSeen}\;j = \mathrm{true}$, or there exist $g : \mathrm{List}\;\mathbb{Z}$ and $\mathrm{kids} : \mathrm{List}\;\mathrm{Box}$ with $\mathrm{farKids}\;j\;g = \mathrm{some}\;\mathrm{kids}$ such that $\forall K \in \mathrm{kids},\; \forall \rho\;t,\; \mathrm{FirstAt}\;(\mathrm{boxAt}\;K\;\rho)\;t \implies \mathrm{Closed}\;1\;(\mathrm{boxAt}\;K\;\rho)\;(t + 1)$.
--
--   Then the blank grid is closed to depth $3$ from time $0$:
--
--   $$\mathrm{Closed}\;3\;[]\;0.$$
--
--   This is the check-agnostic depth-$3$ covering reduction feeding into `three_black_cells_t` and `threeBlackCells_of_tasks`, independent of which sound verifiers discharge the near and far obligations.
--
--   **Formalization Note.** Formalized in `LangtonsAnt.ThreeCellsBig` (lines 75–117).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/ThreeCellsBig.lean#L75-L117

import Definitions.hex_4b.hex_51.Def_LangtonsAnt_ThreeCellsBig
open LangtonsAnt

theorem LangtonsAnt.closed_blank_g (hB : blankCheck = true)
    (hN : ∀ t, t < P * 141 → (∀ s, s < t → bpos s ≠ bpos t) → Closed 2 [bpos t] (t + 1))
    (hF : ∀ j, j < P → farSeen j = true ∨ ∃ g kids, farKids j g = some kids ∧
      ∀ K, K ∈ kids → ∀ ρ t, FirstAt (boxAt K ρ) t → Closed 1 (boxAt K ρ) (t + 1)) :
    Closed 3 [] 0 := by sorry
