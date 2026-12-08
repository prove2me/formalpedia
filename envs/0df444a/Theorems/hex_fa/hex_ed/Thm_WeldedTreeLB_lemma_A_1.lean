-- Prove2me | Theorems.hex_fa.hex_ed.Thm_WeldedTreeLB_lemma_A_1
-- name    : WeldedTreeLB.lemma_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:02.442536+00:00
-- url     : https://prove2.me/theorems/faed6789-fd48-58a0-bf32-16b44d565c35
-- title:
--   Lemma A.1 — recovering the core from the database
-- statement:
--   For every even $n\ge2$ and every nonzero color-word state $|A,B\rangle$ (well-formed $(A,B)$ with $M(A,B)\neq\emptyset$): over its support the top labeling $P_{\mathrm{top}}(D)$ is constant and the abstract marked, edge-colored core forest read from $D$ is constant up to isomorphism (forgetting embedded positions, rooting and which edges are welds; keeping edge colors and marked labels); it is isomorphic to $C(A,B)$ of Definition 3.14; each component contains a mark and has at most one unmarked leaf; such a leaf lies at depth $n$, its incident core edge is a weld edge, and it lies in the component's initial block.
--
--   Differences from the source:
--   - encoding: n even (N = 2^n) → Even n ∧ 2 ≤ n; reason: at n = 0 each root is its own leaf, so leaf colors and the welds are undefined; every even n ≥ 2 is covered
--   - reading: the lesser color on "the lower child" (p. 11) → the lesser color on the child (2a+1)_{d+1}, the greater on (2a)_{d+1}; reason: a picture convention; the other choice is the image under a tree symmetry preserving the ensemble
--   - reading: "the core read from the database": the smallest subtree containing the recorded labels and stored weld endpoints in each component of the graph of in-block ordinary edges and stored welds (p. 30) → CoreVert: vertices on paths (in that graph) between terminals (labeled block vertices, stored weld endpoints); reason: in a tree component the union of terminal-to-terminal paths is the smallest subtree containing the terminals
--   - reading: "the component's initial block" → the block reached by the first n/2 letters of every word whose path ends in the component; reason: Definition 3.14: all words of A_p share the initial block indexed by p
--   - encoding: "the abstract forest … retains edge colors and marked labels" → AbsForest.Iso: a bijection of vertex sets preserving colored adjacency and marks; reason: literal
-- source:
--   Carolan, Childs, Coudron, Gilani, A quantum lower bound for path finding in welded trees, arXiv:2609.26712v1, Lemma A.1, p. 30

import Mathlib
import Definitions.hex_99.hex_b4.Def_WeldedTreeLB_Basic
import Definitions.hex_0c.hex_e0.Def_WeldedTreeLB_Welded
import Definitions.hex_6d.hex_6b.Def_WeldedTreeLB_Oracle
import Definitions.hex_7c.hex_02.Def_WeldedTreeLB_ColorWord
import Definitions.hex_90.hex_21.Def_WeldedTreeLB_CoreRead

namespace WeldedTreeLB

/-- **Lemma A.1** (Recovering the core from the database; arXiv:2609.26712v1, Lemma A.1, p. 30).
For every even `n ≥ 2` and every nonzero color-word state `|A, B⟩` (well-formed description with
`M(A, B) ≠ ∅`): over its support `M(A, B)` the top labeling `P_top(D)` is constant and the abstract
marked, edge-colored core forest read from `D` is constant up to isomorphism; that forest is
isomorphic to `C(A, B)` (Definition 3.14); each core component contains a marked vertex and has at
most one unmarked leaf; and such a leaf `z` is a weld endpoint (a leaf of depth `n` whose only core
edge is a stored weld) lying in the component's initial block (the block entered by the first `n/2`
letters of every word that ends in the component). -/
theorem lemma_A_1 (n : ℕ) (hn : Even n) (h2 : 2 ≤ n) (d : Desc n) (hd : d.WF)
    (hne : (Mset d).Nonempty) :
    (∀ D ∈ Mset d, ∀ D' ∈ Mset d, ptop D = ptop D' ∧ (dbForest D).Iso (dbForest D')) ∧
    (∀ D ∈ Mset d, (dbForest D).Iso (cwForest d)) ∧
    (∀ D ∈ Mset d, ∀ z, CoreVert D z →
      (∃ v, SameCoreComp D z v ∧ D.1 v ≠ none) ∧
      (∀ z₁ z₂, SameCoreComp D z z₁ → SameCoreComp D z z₂ → IsCoreLeaf D z₁ → IsCoreLeaf D z₂ →
        D.1 z₁ = none → D.1 z₂ = none → z₁ = z₂) ∧
      (IsCoreLeaf D z → D.1 z = none →
        z.depth = n ∧
        (∀ v, CoreVert D v → (dbGraph D).Adj z v → ∃ c, treeNbr z c = none ∧ nbr D.2 c z = some v) ∧
        ∀ p ∈ d.rooted, n / 2 ≤ p.2.length →
          (∃ u, walkEnd D.2 (root n p.1) p.2 = some u ∧ SameCoreComp D z u) →
          ∃ r, walkEnd D.2 (root n p.1) (p.2.take (n / 2)) = some r ∧ blockOf z = blockOf r)) := by sorry

end WeldedTreeLB
