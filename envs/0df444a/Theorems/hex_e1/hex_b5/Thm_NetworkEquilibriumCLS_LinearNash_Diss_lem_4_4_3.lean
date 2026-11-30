-- Prove2me | Theorems.hex_e1.hex_b5.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lem_4_4_3
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.lem_4_4_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:53:19.942344+00:00
-- url     : https://prove2.me/theorems/e1b5edaf-04d5-4cba-8c01-63d1ee9d2e87
-- title:
--   Lemma 4.4.3: u^0 ≠ u^1 and η ≠ λ
-- statement:
--   Let $D$ be a NOR circuit in the normal form of p.98 (`NorCkt.WF`, `NorCkt.Spec`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be a robust local optimum of $G_C$ (`BNet.RobustOpt`). Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node, $1$ (black) meaning the colour of the constant $T$, and $\bar\kappa=1-\kappa$ for $\kappa\in\{0,1\}$. Node names follow Figures 4.4–4.10 of the dissertation.
--
--   Lemma 4.4.3 of the dissertation: in every robust local optimum the two nodes $u^0,u^1$ of Figure 4.4 have different colours, and every node $\eta^\kappa_k$ of Figure 4.10 has a colour different from its neighbour $\lambda^{\bar\kappa}_k$:
--   $$c(u^0)\ne c(u^1),\qquad c(\eta^\kappa_k)\ne c(\lambda^{\bar\kappa}_k)\quad(\kappa\in\{0,1\},\ 1\le k\le n).$$
--   The first claim holds because $u^0,u^1$ are biased to different colours by Type 10; the second because $\lambda$ has a single core edge, heavier than all gadget edges reading it.
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: Lemma 4.4.3, p.106

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.lem_4_4_3 (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool)
    (hc : (dissNet D).RobustOpt c) :
    BNet.blk c (vU 0) ≠ BNet.blk c (vU 1) ∧
      ∀ κ < 2, ∀ k, 1 ≤ k → k ≤ D.n → BNet.blk c (v7 D κ k 3) ≠ BNet.blk c (v7 D (1 - κ) k 4) := by sorry
