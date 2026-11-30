-- Prove2me | Theorems.hex_e0.hex_79.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_13
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.bias_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:52:58.594067+00:00
-- url     : https://prove2.me/theorems/e079badd-c239-4a36-83b6-ff86258f6b47
-- title:
--   Type 13 bias specification
-- statement:
--   Let $D$ be a well-formed NOR circuit (`NorCkt.WF`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be any colouring with $c(T)\ne c(F)$. Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node ($1$ = black = the colour of $T$). A bias entry $(t,\beta)$ on a node means: the gadget pulls the node towards the raw colour $t$ with weight $\beta$.
--
--   Bias specification of the component of Type 13: for $\kappa\in\{0,1\}$, $1\le i\le N$ and $1\le j\le 12$, the node $u^\kappa_{i,j}$ carries one bias of weight $b_{13}$. If $\mathrm{col}(y^\kappa_{2i+1})=\mathrm{col}(y^\kappa_{2i-1})$, the targets of $u_1,\dots,u_{12}$ are $0,1,0,1,0,1,0,1,1,0,1,0$. Otherwise they are
--   $$\alpha_1,\ \neg\alpha_1,\ 1,\ 0,\ \alpha_2,\ \neg\alpha_2,\ 1,\ 0,\ \alpha_1\wedge\alpha_2,\ \neg(\alpha_1\wedge\alpha_2),\ 0,\ 1,$$
--   with $\alpha_j=\mathrm{col}(\alpha^\kappa_{i,j})$. (The text version reads "$\alpha_2\wedge\alpha_2$" for $u_9$, a typo for $\alpha_1\wedge\alpha_2$.)
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: description of the component of Type 13, p.105

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.bias_13 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (h01 : c 0 ≠ c 1) :
    ∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.N → ∀ j, 1 ≤ j → j ≤ 12 →
      (dissNet D).biasNbr c (vg D κ i (8 + j)) =
        [(rawCol c ((if BNet.blk c (vy D κ (2 * i + 1)) = BNet.blk c (vy D κ (2 * i - 1)) then
            [false, true, false, true, false, true, false, true, true, false, true, false]
          else [BNet.blk c (vg D κ i 1), !BNet.blk c (vg D κ i 1), true, false, BNet.blk c (vg D κ i 2), !BNet.blk c (vg D κ i 2),
            true, false, BNet.blk c (vg D κ i 1) && BNet.blk c (vg D κ i 2), !(BNet.blk c (vg D κ i 1) && BNet.blk c (vg D κ i 2)),
            false, true]).getD (j - 1) false), b13 D)] := by sorry
