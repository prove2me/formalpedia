-- Prove2me | Theorems.hex_e1.hex_cd.Thm_RSGPaper_thm_4_2_eig_np_complete
-- name    : RSGPaper.thm_4_2_eig_np_complete
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T23:23:01.707367+00:00
-- url     : https://prove2.me/theorems/e1cd4096-ec5a-4804-afa8-6d0357598633
-- title:
--   EIG recognition is $\mathsf{NP}$-complete on vertex-transitive bipartite graphs without modules
-- statement:
--   Edge involutive graph recognition is $\mathsf{NP}$-complete under polynomial-time many-one reductions, even on connected vertex-transitive bipartite graphs without nontrivial modules:
--
--   1. the EIG language is in $\mathsf{NP}$;
--   2. every $\mathsf{NP}$ language reduces to EIG recognition by a polynomial-time many-one reduction whose every output encodes a connected, vertex-transitive, bipartite graph without nontrivial modules in which every edge $\{u,v\}$ has an automorphism $f$ exchanging $u$ and $v$ with $f^4=1$.
--
--   A module is a vertex set $M$ such that every vertex outside $M$ is adjacent to all of $M$ or to none of it; it is nontrivial when $2\le|M|\le|V|-1$.
--
--   **Formalization Note** Algorithms are deterministic finite multi-stack Turing machines (Mathlib's `TM2`) with Boolean input and output alphabets, counted in machine steps. Graphs are encoded as the vertex count $n$ in unary, a separator, and the row-major adjacency matrix; 3-CNF formulas use the binary encoding of the published `rsg_recognition_core` module. Since variable indices can be arbitrarily large, every $3$-SAT bound carries a factor polynomial in the input length $|w|$, and $s+1$ replaces $s$ so that the bounds are positive at $s=0$.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Theorem 4.2 (p. 9)

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity

open RSGRecognition

namespace RSGPaper

theorem thm_4_2_eig_np_complete :
    InNP eigLanguage ∧
      NPHardOn (fun w => ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj),
          w = graphWord G adj ∧ G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧
            NoNontrivialModule G ∧
            ∀ u v, G.Adj u v → ∃ f : GraphAut G, f.val u = v ∧ f.val v = u ∧ f ^ 4 = 1)
        eigLanguage := by sorry

end RSGPaper
