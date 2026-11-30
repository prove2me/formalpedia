-- Prove2me | Theorems.hex_f3.hex_c9.Thm_MSTCuts2027_Parallel_Impl_prune_edges_spec
-- name    : MSTCuts2027.Parallel.Impl.prune_edges_spec
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:14:52.845494+00:00
-- url     : https://prove2.me/theorems/f3c9cea2-2415-5554-a3fc-76c8ac2d3ae3
-- title:
--   DACPruneEdges for a whole block: all trees $T(x)$, $x\in A$, concurrently
-- statement:
--   Let the vertex array list disjoint blocks $A$ (at position $l_A$) and $B\neq\emptyset$ (at position $l_B$), and suppose every table entry $M(u,v)$ for distinct $u,v\in B$ points into the cut store. Started on a ready memory, DACPruneEdges$(A,B)$ halts; afterwards, for every $x\in A$, the complete recursion tree $T(x)$ towards $B$ is stored and its rounds cell holds $\lceil\log_2|B|\rceil$. It writes only cells of the trees $T(x)$, $x\in A$, and their rounds cells; it reads only cell $0$, the vertex array, those tree cells, table entries of pairs of $B$ and the cut cells they point to; and
--
--   $$\text{work}\le c\,(|A|\,|B|+1),\qquad \text{depth}\le c\,(\lceil\log_2|B|\rceil+1)$$
--
--   for a constant $c$ independent of all data.
--
--   **Formalization Note** The statement is about the program `algorithms` of the definition MSTCuts2027_Parallel_Algorithms, run on the machine `machine P` with word size $(n+2)^6$; footprints are upper bounds on the sets of locations read and written, which is what the exclusive-write discipline of a concurrent loop requires.
-- source:
--   Baswana–Roy, Using MSTs to Compute All-Pairs Mincuts and Beyond ..., STOC 2027 submission #21, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/21.pdf, Algorithm 8 (printed p. 21); Lemma 14(5); Appendix E item 2 (printed p. 24)

import Mathlib
import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Definitions.hex_0c.hex_ab.Def_MSTCuts2027_Parallel_ProgramLogic
import Definitions.hex_82.hex_7b.Def_MSTCuts2027_Parallel_Invariants
namespace MSTCuts2027.Parallel.Impl

theorem prune_edges_spec : ∃ c : ℕ, ∀ (n : ℕ) (P : Oracle ℝ n) (σ : Store ℝ) (la lb : ℕ)
    (LA LB : List (Fin n)),
    IsReady n σ → LB ≠ [] → OrdOK σ la LA → OrdOK σ lb LB → Disjoint LA.toFinset LB.toFinset →
    (∀ u ∈ LB, ∀ v ∈ LB, u ≠ v → ∃ p : ℕ, σ.mem (tableAddr n u v) = (p : ℤ) ∧
      cutBase n ≤ p ∧ p + n ≤ roundsBase n) →
    ∃ o, Halts (machine P) algorithms Prog.pPruneEdges
        [(la : ℤ), (LA.length : ℤ), (lb : ℤ), (LB.length : ℤ)] σ o ∧
      (∀ x ∈ LA, IsRecursionTree o.store.mem x lb LB ∧
        o.store.mem (roundsAddr n x lb) = (Nat.clog 2 LB.length : ℤ)) ∧
      (∀ ℓ ∈ o.writes, ∃ x ∈ LA, ℓ ∈ treeCells n x lb ∨ ℓ = Loc.word (roundsAddr n x lb)) ∧
      (∀ ℓ ∈ o.reads, ℓ ∈ SharedLoc n ∨ (∃ x ∈ LA, ℓ ∈ treeCells n x lb) ∨
        ℓ ∈ tableCells n LB.toFinset LB.toFinset ∨ ℓ ∈ ptrCells n σ.mem LB.toFinset) ∧
      o.work ≤ c * (LA.length * LB.length + 1) ∧ o.depth ≤ c * (Nat.clog 2 LB.length + 1) := by sorry

end MSTCuts2027.Parallel.Impl
