-- Prove2me | Theorems.hex_db.hex_dd.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lem_4_4_6_8
-- name    : NetworkEquilibriumCLS.LinearNash.Diss.lem_4_4_6_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:53:13.749718+00:00
-- url     : https://prove2.me/theorems/dbdd5fc4-664d-43a1-87fd-135a04060ca0
-- title:
--   Lemmas 4.4.6–4.4.8: Type 7 transfer and y/z propagation
-- statement:
--   Let $D$ be a NOR circuit in the normal form of p.98 (`NorCkt.WF`, `NorCkt.Spec`) with $n$ inputs, $m$ output bits and $N$ gates, let $G_C$ be the biased network `dissNet D` of the proof of Theorem 4.4.2, and let $c$ be a robust local optimum of $G_C$ (`BNet.RobustOpt`). Write $\mathrm{col}(v)\in\{0,1\}$ for the colour of a node, $1$ (black) meaning the colour of the constant $T$, and $\bar\kappa=1-\kappa$ for $\kappa\in\{0,1\}$. Node names follow Figures 4.4–4.10 of the dissertation.
--
--   Lemmas 4.4.6–4.4.8 with Claim 4.4.7 of the dissertation. For $\kappa\in\{0,1\}$ and $1\le k\le n$ write $w^\kappa_{k,1}=g^\kappa_{2m+k}$, $w^\kappa_{k,2}=g^\kappa_{2m+n+k}$.
--
--   1. (Claim 4.4.7) $\mathrm{col}(\hat d^\kappa_k)=\neg\mathrm{col}(d^\kappa)$.
--   2. (Lemma 4.4.6, first part) If $\mathrm{col}(d^\kappa)=1$ then $c(\theta^\kappa_{k,1})\ne c(\eta^\kappa_k)$ and $c(\theta^\kappa_{k,2})\ne c(\eta^\kappa_k)$; hence flipping $w^\kappa_{k,1}$ or $w^\kappa_{k,2}$ does not change the cut by a weight of Type 7.
--   3. (Lemma 4.4.6, second part) If $\mathrm{col}(d^\kappa)=0$ and $\mathrm{col}(w^\kappa_{k,1})=\mathrm{col}(w^\kappa_{k,2})$ then $\mathrm{col}(w^\kappa_{k,1})\ne\mathrm{col}(\eta^\kappa_k)$.
--   4. (Lemma 4.4.8) For $1\le j\le 2N+1$: if $\mathrm{col}(z^\kappa_j)=1$ then $\mathrm{col}(y^\kappa_{j-1})=0$.
--   5. (Lemma 4.4.8) For $j\le 2N+1$: if $\mathrm{col}(y^\kappa_j)=0$ then $\mathrm{col}(y^\kappa_p)=0$ and $\mathrm{col}(z^\kappa_p)=1$ for all $p\le j$.
--
--   These are the transfer facts at the Type 6/7 subgraphs and the downward propagation of unnatural values along the $y/z$ chain of Figure 4.6.
--
--   **Formalization Note** Statements are about colours only, in the notation of `Definitions.Def_NetworkEquilibriumCLS_LinearNash_DissColors`. The construction differs from the dissertation only as recorded in the definition of `dissNet` (Types 8 and 15 simplified, Type 11 dropped, gadgets modelled as ideal biases with look-weight slack).
-- source:
--   T. Tscheuschner, The Complexity of Local Max-Cut, PhD dissertation, University of Paderborn, 2012 (https://digital.ub.uni-paderborn.de/hsx/download/pdf/442308), proof of Theorem 4.4.2: Lemma 4.4.6, Claim 4.4.7 and Lemma 4.4.8, pp.107–109

import Definitions.hex_a9.hex_3b.Def_NetworkEquilibriumCLS_LinearNash_DissColors
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem NetworkEquilibriumCLS.LinearNash.Diss.lem_4_4_6_8 (D : NorCkt) (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool)
    (hc : (dissNet D).RobustOpt c) :
    ∀ κ < 2,
      (∀ k, 1 ≤ k → k ≤ D.n → BNet.blk c (v7 D κ k 0) = !BNet.blk c (vd κ)) ∧
      (BNet.blk c (vd κ) = true → ∀ k, 1 ≤ k → k ≤ D.n →
        BNet.blk c (v7 D κ k 1) ≠ BNet.blk c (v7 D κ k 3) ∧ BNet.blk c (v7 D κ k 2) ≠ BNet.blk c (v7 D κ k 3)) ∧
      (BNet.blk c (vd κ) = false → ∀ k, 1 ≤ k → k ≤ D.n →
        BNet.blk c (vg D κ (2 * D.m + k) 0) = BNet.blk c (vg D κ (2 * D.m + D.n + k) 0) →
        BNet.blk c (vg D κ (2 * D.m + k) 0) ≠ BNet.blk c (v7 D κ k 3)) ∧
      (∀ j, 1 ≤ j → j ≤ 2 * D.N + 1 → BNet.blk c (vz D κ j) = true → BNet.blk c (vy D κ (j - 1)) = false) ∧
      (∀ j, j ≤ 2 * D.N + 1 → BNet.blk c (vy D κ j) = false →
        ∀ p ≤ j, BNet.blk c (vy D κ p) = false ∧ BNet.blk c (vz D κ p) = true) := by sorry
