-- Prove2me | Theorems.hex_f2.hex_46.Thm_Cycbp_finset_enum
-- name    : Cycbp.finset_enum
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:47:31.512607+00:00
-- url     : https://prove2.me/theorems/f246a2eb-dbe4-53fb-9619-d9bc9d7cdb78
-- title:
--   Injective enumeration of a finite set by natural-number indices
-- statement:
--   Let $V$ be a type with a given element $d\in V$ (which only guarantees that $V$ is nonempty), and let $A\subseteq V$ be a finite set with $|A|$ elements. Then there is a map $\alpha:\mathbb N\to V$ such that
--
--   1. $\alpha(i)\in A$ for every $i<|A|$, and
--   2. $\alpha$ is injective on $\{0,1,\dots,|A|-1\}$: for $i,j<|A|$, $\alpha(i)=\alpha(j)$ implies $i=j$.
--
--   This is a bookkeeping lemma for building explicit paths as functions on natural-number indices. It is used in the clique lemma for stable graphs, which picks distinct vertices from the two sides of a spanning complete bipartite graph to form a path on $k$ vertices; that lemma is part of the structure analysis of stable graphs for the even-$k$ upper bound of Theorem 1.2 of Fabian, Morris and Szabó.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Mathlib.Data.List.GetD

namespace Cycbp

universe u

theorem finset_enum {V : Type u} (A : Finset V) (d : V) : ∃ α : ℕ → V,
    (∀ i, i < A.card → α i ∈ A) ∧ ∀ i j, i < A.card → j < A.card → α i = α j → i = j := by sorry

end Cycbp
