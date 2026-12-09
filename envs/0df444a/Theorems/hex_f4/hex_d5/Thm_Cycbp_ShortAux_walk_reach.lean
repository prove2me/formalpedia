-- Prove2me | Theorems.hex_f4.hex_d5.Thm_Cycbp_ShortAux_walk_reach
-- name    : Cycbp.ShortAux.walk_reach
-- status  : Proved
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:10:17.728501+00:00
-- url     : https://prove2.me/theorems/f4d50677-045b-5aae-b165-f87d0880aae1
-- title:
--   Vertices of a walk inside a set are reachable within the induced subgraph
-- statement:
--   Let $G'$ be a graph on a vertex set $V$, let $M\subseteq V$ be a finite set, and let $W$ be a walk in $G'$ from $u$ to $v$ all of whose vertices lie in $M$. Write $G'[M]$ for the subgraph of $G'$ induced on $M$. Then for every vertex $z$ of $W$, the vertex $z$ is reachable from $u$ in $G'[M]$, i.e. there is a walk from $u$ to $z$ in $G'[M]$.
--
--   This is a bookkeeping lemma for the short case of the even-$k$ upper bound in the Lean proof of Theorem 1.2 of Fabian, Morris and Szabó: there the process is run on a small induced subgraph containing a $k$-cycle and an odd walk, and this lemma shows that the induced subgraph is connected.
-- source:
--   Lean 4 formalization of Theorem 1.2 of D. Fabian, P. Morris, T. Szabó, "Slow graph bootstrap percolation I: Cycles", arXiv:2308.00498v3 (https://arxiv.org/abs/2308.00498v3); support item of the proof tree of FMS1.maxRunningTime_cycleGraph.

import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_25.hex_4d.Def_Cycbp_CyclePend
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions

namespace Cycbp

open SimpleGraph

universe u

namespace ShortAux

variable {V : Type u}

theorem walk_reach {G' : SimpleGraph V} (M : Finset V) {u v : V} (p : G'.Walk u v) :
    (∀ z ∈ p.support, z ∈ M) → ∀ (hu : u ∈ M) (z : V) (hz : z ∈ M), z ∈ p.support →
      (G'.comap (Function.Embedding.subtype (· ∈ M))).Reachable ⟨u, hu⟩ ⟨z, hz⟩ := by sorry

end ShortAux

end Cycbp
