-- Prove2me | Theorems.hex_e9.hex_e8.Thm_FoundationsML_MultiClass_pruned_tree_lambda_in_weakest_link_sequence
-- name    : FoundationsML.MultiClass.pruned_tree_lambda_in_weakest_link_sequence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T08:05:54.882819+00:00
-- url     : https://prove2.me/theorems/e9e8ec75-148d-48e1-8136-1747b953a2aa
-- title:
--   $\mathrm{tree}_\lambda$ lies in the weakest-link pruning sequence
-- statement:
--   Let $T$ be a binary decision tree in which every node $n$ carries $|n|F(n)$, its total impurity if it were a leaf. Let $\lambda\in\mathbb R$, and let $T_\lambda$ be a sub-tree of $T$ (obtained by collapsing internal nodes) that minimizes
--   $$
--   G_\lambda(\mathrm{tree})=\sum_{n\in\widetilde{\mathrm{tree}}}|n|F(n)+\lambda|\widetilde{\mathrm{tree}}|
--   $$
--   among all prunings of $T$, and has the fewest leaves among the minimizers. This is the sub-tree $\mathrm{tree}_\lambda$ of (9.15), which is unique.
--
--   Let $\mathrm{tree}^{(0)}=T,\ \mathrm{tree}^{(1)},\dots$ be the weakest-link pruning sequence: $\mathrm{tree}^{(i+1)}$ is obtained from $\mathrm{tree}^{(i)}$ by collapsing every internal node $n'$ that attains the smallest per-node increase
--   $$
--   r(\mathrm{tree}^{(i)},n')=\frac{|n'|F(n')-\widehat R(\mathrm{tree}')}{|\widetilde{\mathrm{tree}'}|-1},
--   $$
--   where $\mathrm{tree}'$ is the sub-tree of $\mathrm{tree}^{(i)}$ rooted at $n'$. Then:
--
--   1. the sequence reaches a single node after at most $|\widetilde T|-1$ steps, i.e. $\mathrm{tree}^{(|\widetilde T|-1)}$ is a leaf;
--   2. $\mathrm{tree}_\lambda$ is among the elements of the sequence: $\mathrm{tree}_\lambda=\mathrm{tree}^{(i)}$ for some $i<|\widetilde T|$.
--
--   This is the claim on p. 228 that "the sub-tree $\mathrm{tree}_\lambda$ can be shown to be among the elements of the sequence $\mathrm{tree}^{(0)},\dots,\mathrm{tree}^{(n)}$". It justifies selecting $\lambda$ by cross-validation over the finitely many trees of the sequence. The statement holds for every real $\lambda$, with no assumption on the node costs.
--
--   **Formalization Note** Trees, prunings and $G_\lambda$ are `CostTree`, `IsPruning` and `objective` from `Def_FoundationsML_MultiClass_CostTree`. The sequence is `pruneSeq` from `Def_FoundationsML_MultiClass_WeakestLink`. The hypothesis `hTs` is exactly the defining property of $\mathrm{tree}_\lambda$ used in `pruned_tree_lambda_unique`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.3.3, p. 228: "The sub-tree tree_lambda can be shown to be among the elements of the sequence tree(0),...,tree(n)"

import Mathlib
import Definitions.hex_57.hex_15.Def_FoundationsML_MultiClass_WeakestLink

open FoundationsML.MultiClass.CostTree

namespace FoundationsML.MultiClass

theorem pruned_tree_lambda_in_weakest_link_sequence (lam : ℝ) (T Ts : CostTree)
    (hTs : IsPruning Ts T ∧
      (∀ T' : CostTree, IsPruning T' T → objective lam Ts ≤ objective lam T') ∧
      (∀ T' : CostTree, IsPruning T' T → objective lam T' = objective lam Ts →
        numLeaves Ts ≤ numLeaves T')) :
    (∃ c, pruneSeq T (numLeaves T - 1) = CostTree.leaf c) ∧
      ∃ i, i < numLeaves T ∧ pruneSeq T i = Ts := by sorry

end FoundationsML.MultiClass
