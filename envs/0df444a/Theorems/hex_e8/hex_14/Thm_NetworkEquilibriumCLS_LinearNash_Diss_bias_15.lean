-- Prove2me | Theorems.hex_e8.hex_14.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_15
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.bias_15
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:52:49.18904+00:00
-- url     : https://prove2.me/theorems/e814a8eb-96e0-51e4-bdc4-0338ad6797e4
-- title:
--   Type 15 bias specification
-- statement:
--   Let $D$ be a well-formed NOR circuit (`NorCkt.WF`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be any colouring with $c(T)\ne c(F)$. Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node ($1$ = black = the colour of $T$). A bias entry $(t,\beta)$ on a node means: the gadget pulls the node towards the raw colour $t$ with weight $\beta$.
--
--   Bias specification of the component of Type 15 (simplified as in the definition of `dissNet`): for $\kappa\in\{0,1\}$ and $1\le i\le N$ the only bias on $g^\kappa_i$ pulls it to $\mathrm{col}(\alpha^\kappa_{i,1})\wedge\mathrm{col}(\alpha^\kappa_{i,2})$ with weight $b_{15}=1$.
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: description of the component of Type 15, p.106

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.bias_15 (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (h01 : c 0 ≠ c 1) :
    ∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.N →
      (dissNet D).biasNbr c (vg D κ i 0) = [(rawCol c (BNet.blk c (vg D κ i 1) && BNet.blk c (vg D κ i 2)), b15)] := by sorry
