-- Prove2me | Theorems.hex_f3.hex_04.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lookW_bound
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.lookW_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:53:41.928601+00:00
-- url     : https://prove2.me/theorems/f304fa86-5d62-4b9a-ab7f-d5f0ecea59a2
-- title:
--   Look-weight bounds of $G_C$
-- statement:
--   Let $D$ be a well-formed NOR circuit (`NorCkt.WF`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be any colouring with $c(T)\ne c(F)$. Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node ($1$ = black = the colour of $T$). A bias entry $(t,\beta)$ on a node means: the gadget pulls the node towards the raw colour $t$ with weight $\beta$.
--
--   Look-weight bounds for `dissNet D`, where $\Lambda(v)$ is the total weight of the gadget edges reading the core node $v$ (`BNet.lookW`):
--
--   1. $\Lambda(v)\le\Lambda_{\mathrm{tot}}$ (`lightG D`) for every $v$;
--   2. $\Lambda(x^\kappa_k)<b_8$, $\Lambda(y^\kappa_j)<b_9$, $\Lambda(\alpha^\kappa_{i,1}),\Lambda(\alpha^\kappa_{i,2})<b_{12}$;
--   3. $\Lambda(v)\ne0$ only for $v=F$ and the nodes $x^\kappa_k,\lambda^\kappa_k,y^\kappa_j,\alpha^\kappa_{i,1},\alpha^\kappa_{i,2}$.
--
--   So every looked-at node has its ties broken by a bias of lower type than every component reading it (the look-weight rule of p.100).
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: p.100 (scaling of the components) and Table 4.1, p.106

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.lookW_bound (D : NorCkt) (hW : D.WF) :
    (∀ v, (dissNet D).lookW v ≤ lightG D) ∧
      (∀ κ < 2, ∀ k, 1 ≤ k → k ≤ D.n → (dissNet D).lookW (vx D κ k) < b8 D) ∧
      (∀ κ < 2, ∀ j, j ≤ 2 * D.N + 1 → (dissNet D).lookW (vy D κ j) < b9 D) ∧
      (∀ κ < 2, ∀ i, 1 ≤ i → i ≤ D.N →
        (dissNet D).lookW (vg D κ i 1) < b12 D ∧ (dissNet D).lookW (vg D κ i 2) < b12 D) ∧
      (∀ v, (dissNet D).lookW v ≠ 0 → v = 1 ∨ ∃ κ < 2,
        (∃ k, 1 ≤ k ∧ k ≤ D.n ∧ (v = vx D κ k ∨ v = v7 D κ k 4)) ∨
        (∃ j, j ≤ 2 * D.N + 1 ∧ v = vy D κ j) ∨
        (∃ i, 1 ≤ i ∧ i ≤ D.N ∧ (v = vg D κ i 1 ∨ v = vg D κ i 2))) := by sorry
