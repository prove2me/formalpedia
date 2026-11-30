-- Prove2me | Theorems.hex_e5.hex_11.Thm_MSTCuts2027_Parallel_Impl_prune_one_spec
-- name    : MSTCuts2027.Parallel.Impl.prune_one_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:15:57.458923+00:00
-- url     : https://prove2.me/theorems/e51142e8-5aa5-4847-921a-b51b88016679
-- title:
--   DACPruneEdges for one vertex: the complete recursion tree $T(x)$ in $O(|B|)$ work
-- statement:
--   Let the vertex array list a nonempty block $L$ of $s$ distinct vertices at positions $l,\dots,l+s-1$, let $x\notin L$, and suppose every table entry $M(u,v)$ for distinct $u,v\in L$ points into the cut store. Started on a ready memory, Algorithm 8 for $x$ halts with the complete recursion tree $T(x)$ (with $\lceil\log_2 s\rceil$ rounds above the leaves) stored in memory, records the number of rounds, writes only cells of $T(x)$ and its rounds cell, reads only cell $0$, the vertex array, cells of $T(x)$, table entries of pairs of $L$ and the cut cells they point to, and satisfies
--
--   $$\text{work}\le c\,s,\qquad \text{depth}\le c\,(\lceil\log_2 s\rceil+1)$$
--
--   for a constant $c$ independent of all data.
--
--   This is the cost part of Lemma 12, with the footprint that makes the trees of different vertices independent (Lemma 14(5)).
--
--   **Formalization Note** The statement is about the program `algorithms` of the definition MSTCuts2027_Parallel_Algorithms, run on the machine `machine P` with word size $(n+2)^6$; footprints are upper bounds on the sets of locations read and written, which is what the exclusive-write discipline of a concurrent loop requires.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, Algorithm 8 (printed p. 21); Lemma 12; recursion tree T(x) (printed p. 22)

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
namespace MSTCuts2027.Parallel.Impl

theorem prune_one_spec : ∃ c : ℕ, ∀ (n : ℕ) (P : Oracle ℝ n) (σ : Store ℝ) (x : Fin n) (l : ℕ)
    (L : List (Fin n)),
    IsReady n σ → L ≠ [] → OrdOK σ l L → x ∉ L →
    (∀ u ∈ L, ∀ v ∈ L, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n) →
    ∃ o, Halts (machine P) algorithms Prog.pPruneOne [((x : ℕ) : ℤ), (l : ℤ), (L.length : ℤ)] σ o ∧
      IsRecursionTree o.store.mem x l L ∧
      o.store.mem (roundsAddr n x l) = (Nat.clog 2 L.length : ℤ) ∧
      (∀ ℓ ∈ o.writes, ℓ ∈ treeCells n x l ∨ ℓ = Loc.word (roundsAddr n x l)) ∧
      (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ ℓ ∈ treeCells n x l ∨
        ℓ ∈ tableCells n L.toFinset L.toFinset ∨ ℓ ∈ ptrCells n σ.mem L.toFinset) ∧
      o.work ≤ c * L.length ∧ o.depth ≤ c * (Nat.clog 2 L.length + 1) := by sorry

end MSTCuts2027.Parallel.Impl
