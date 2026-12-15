-- Prove2me | Theorems.hex_fd.hex_6b.Thm_LangtonsAnt_chain_extend
-- name    : LangtonsAnt.chain_extend
-- status  : Proved
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:29:10.296626+00:00
-- url     : https://prove2.me/theorems/fd6b6fe4-91d7-5431-a1c4-4cd939e62019
-- title:
--   Inductive extension of a contact chain over remaining black cells
-- statement:
--   For every $n \in \mathbb{N}$, lists of cells $R, \zeta : \mathrm{List}\; \mathrm{Cell}$, and time bound $T \in \mathbb{N}$, suppose:
--
--   1. $R.\mathrm{length} \le n$,
--   2. $\mathrm{Chain}\; \zeta\; T$ ($\zeta$ is a contact chain, last-met cell first, whose contacts all occur strictly before $T$),
--   3. $\forall z \in R,\; z \notin \zeta$ ($R$ and $\zeta$ are disjoint), and
--   4. $\forall s < T,\; (\mathrm{run}\; s\; (\mathrm{ofCells}\; \zeta)).\mathrm{pos} \notin R$ (the $\zeta$-ant visits no cell of $R$ before step $T$).
--
--   Then there exist a contact chain $\zeta' : \mathrm{List}\; \mathrm{Cell}$ and bound $T' \in \mathbb{N}$ such that $\mathrm{Chain}\; \zeta'\; T'$, every element of $\zeta'$ lies in $\zeta$ or $R$, $\zeta'.\mathrm{length} \le \zeta.\mathrm{length} + R.\mathrm{length}$, and the trajectories agree at all times:
--
--   $$\forall t \in \mathbb{N}, \quad \bigl(\mathrm{run}\; t\; (\mathrm{ofCells}\; (\zeta \mathbin{+\!\!+} R))\bigr).\mathrm{pos} = \bigl(\mathrm{run}\; t\; (\mathrm{ofCells}\; \zeta')\bigr).\mathrm{pos}.$$
--
--   This inductive step proves that every finite black-cell configuration shares its complete ant trajectory with a contact chain of no greater cardinality.
--
--   **Formalization Note.** Formalized as `LangtonsAnt.chain_extend` in module `LangtonsAnt.Chains` (lines 95–185).
-- source:
--   Zukai Wang (2026), "Langton's Ant – The Highway Conjecture for Three Black Cells", https://zukskywalker.github.io/PhysAI-Zen/2026/12/10/langtons-ant/ (archive: https://github.com/ZukSkyWalker/PhysAI-Zen/blob/f0b2aca/docs/downloads/langtons-ant-2026-12-14.zip), proofs/langtons_ant/lean/LangtonsAnt/Chains.lean#L95-L185

import Definitions.hex_29.hex_3b.Def_LangtonsAnt_Chains
open LangtonsAnt

theorem LangtonsAnt.chain_extend : ∀ (n : Nat) (R ζ : List Cell) (T : Nat), R.length ≤ n → Chain ζ T →
    (∀ z, z ∈ R → z ∉ ζ) → (∀ s, s < T → (run s (ofCells ζ)).pos ∉ R) →
    ∃ ζ' T', Chain ζ' T' ∧ (∀ z, z ∈ ζ' → z ∈ ζ ∨ z ∈ R) ∧ ζ'.length ≤ ζ.length + R.length ∧
      ∀ t, (run t (ofCells (ζ ++ R))).pos = (run t (ofCells ζ')).pos := by sorry
