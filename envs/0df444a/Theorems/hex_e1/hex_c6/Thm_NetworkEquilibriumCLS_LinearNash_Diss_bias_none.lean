-- Prove2me | Theorems.hex_e1.hex_c6.Thm_NetworkEquilibriumCLS_LinearNash_Diss_bias_none
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.bias_none
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:53:26.63373+00:00
-- url     : https://prove2.me/theorems/e1c65c85-adf3-4e87-a467-3888e68d6431
-- title:
--   Unbiased nodes of $G_C$
-- statement:
--   Let $D$ be a well-formed NOR circuit (`NorCkt.WF`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be any colouring with $c(T)\ne c(F)$. Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node ($1$ = black = the colour of $T$). A bias entry $(t,\beta)$ on a node means: the gadget pulls the node towards the raw colour $t$ with weight $\beta$.
--
--   The nodes $d^0,d^1$ and the Type 6/7 nodes $\hat d^\kappa_k,\theta^\kappa_{k,1},\theta^\kappa_{k,2},\eta^\kappa_k,\lambda^\kappa_k$ ($1\le k\le n$) carry no bias in `dissNet D` (Type 11 is dropped in this construction; the colour of $d^\kappa$ is fixed by its decisive neighbours).
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: Table 4.1, p.106

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.bias_none (D : NorCkt) (hW : D.WF) (c : ℕ → Bool) (h01 : c 0 ≠ c 1) :
    ∀ κ < 2, (dissNet D).biasNbr c (vd κ) = [] ∧
      ∀ k, 1 ≤ k → k ≤ D.n → ∀ t ≤ 4, (dissNet D).biasNbr c (v7 D κ k t) = [] := by sorry
