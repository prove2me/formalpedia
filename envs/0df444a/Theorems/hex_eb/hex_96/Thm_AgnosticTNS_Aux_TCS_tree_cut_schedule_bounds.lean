-- Prove2me | Theorems.hex_eb.hex_96.Thm_AgnosticTNS_Aux_TCS_tree_cut_schedule_bounds
-- name    : AgnosticTNS.Aux.TCS.tree_cut_schedule_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T16:07:08.042133+00:00
-- url     : https://prove2.me/theorems/eb964f71-bfda-5464-a8aa-1123d43dcb4c
-- title:
--   Tree-cut schedule as a learning sequence: $r_i\le\chi^k$, $a_i\le k(1+b\max\{1,\lceil\log_d\chi\rceil\})$
-- statement:
--   This is the tree part of Remark 5.13: the learning-sequence bound contains the tree-cut schedule behind Theorem 6.18.
--
--   Let $G$ be a graph on $V=[n]$ with $n\ge1$, let $d\ge2$ and $\chi\ge1$, and let $(\mathcal T,\{X_t\})$ be a tree-cut decomposition of $G$ of width at most $k$. Then the empty bags can be removed as in Lemma 6.13: there is a tree $\hat T$ on $[m]$ with a partition $\{\hat X_t\}$ of $V$ into nonempty bags of size at most $k$, obtained from $(\mathcal T,\{X_t\})$. Root $\hat T$ at a node $\rho$ and list its nodes as $t_1,\dots,t_m$ in order of non-increasing depth.
--
--   Let $\hat T_t$ denote the rooted subtree of $t$. The schedule
--   $$
--   S_i=\bigcup_{s\in\hat T_{t_i}}\hat X_s,\qquad F_i=\hat X_{t_i},\qquad I_i=\{j: t_j\ \text{is a child of}\ t_i\}
--   $$
--   is a learning sequence of length $L=m$. With $r_i=\chi^{|\mathrm{cut}_G(S_i)|}$, $q_i=\lceil\log_d r_i\rceil$, $a_i=|F_i|+\sum_{j\in I_i}q_j$ and $b=\max_i|I_i|$ the maximum number of children, every step satisfies
--   $$
--   r_i\le\chi^{k},\qquad q_i\le k\max\{1,\lceil\log_d\chi\rceil\},\qquad a_i\le k\bigl(1+b\max\{1,\lceil\log_d\chi\rceil\}\bigr).
--   $$
--
--   The cut of $S_i$ is the cut induced by the edge from $t_i$ to its parent, which has at most $k$ edges, and the cut of the root step is empty. Plugged into Theorem 4.8, these bounds recover the dependence in Theorem 6.18.
--
--   **Formalization Note** The enumeration $t_i$ is a bijection $\sigma$ from the steps to the nodes of $\hat T$. The rooted subtree of $t$ is $\{s:\mathrm{dist}(\rho,s)=\mathrm{dist}(\rho,t)+\mathrm{dist}(t,s)\}$, and $j\in I_i$ iff $\sigma(j)$ is a neighbour of $\sigma(i)$ one level deeper. $\lceil\log_d x\rceil$ is `Nat.clog d x`. The proof imports the platform theorem `AgnosticTNS.Aux.R614.lemma_6_13` (Lemma 6.13).
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Remark 5.13, Eqs. (5.34)–(5.35), p.45

import Mathlib
import Theorems.hex_ad.hex_e0.Thm_AgnosticTNS_Aux_R614_lemma_6_13
import Definitions.hex_25.hex_e1.Def_AgnosticTNS_Supplement_aR
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
open AgnosticTNS AgnosticTNS.Supplement

namespace AgnosticTNS.Aux.TCS

theorem tree_cut_schedule_bounds (n d χ k : ℕ) (G : SimpleGraph (Fin n)) (D : TreeCutDecomp n) (hn : 1 ≤ n)
    (hd : 2 ≤ d) (hχ : 1 ≤ χ) (hw : tcWidth G D ≤ k) :
    ∃ (m : ℕ) (That : SimpleGraph (Fin m)) (Xhat : Fin m → Finset (Fin n)) (ρ : Fin m)
      (Ls : LearningSequence n) (σ : Fin Ls.L → Fin m),
      IsEmptyBagRemoval D That Xhat ∧ (∀ t, (Xhat t).card ≤ k) ∧ Ls.L = m ∧
      Function.Bijective σ ∧
      (∀ i, Ls.F i = Xhat (σ i) ∧
        Ls.S i = (Finset.univ.filter fun s =>
          That.dist ρ s = That.dist ρ (σ i) + That.dist (σ i) s).biUnion Xhat ∧
        ∀ j, j ∈ Ls.I i ↔ That.Adj (σ i) (σ j) ∧ That.dist ρ (σ j) = That.dist ρ (σ i) + 1) ∧
      ∀ i, rr G χ Ls i ≤ χ ^ k ∧ Nat.clog d (rr G χ Ls i) ≤ k * max 1 (Nat.clog d χ) ∧
        aR d Ls (rr G χ Ls) i ≤
          k * (1 + (Finset.univ.sup fun j => (Ls.I j).card) * max 1 (Nat.clog d χ)) := by sorry

end AgnosticTNS.Aux.TCS
