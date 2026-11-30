-- Prove2me | Theorems.hex_f0.hex_09.Thm_RSGPaper_thm_4_1_vig_np_complete
-- name    : RSGPaper.thm_4_1_vig_np_complete
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T23:08:36.387805+00:00
-- url     : https://prove2.me/theorems/f009bddb-535b-5224-abd2-f912b27b4135
-- title:
--   VIG recognition is $\mathsf{NP}$-complete on connected bipartite bounded-degree graphs
-- statement:
--   Vertex involutive graph recognition is $\mathsf{NP}$-complete under polynomial-time many-one reductions, even on connected bipartite graphs of bounded maximum degree:
--
--   1. the VIG language is in $\mathsf{NP}$;
--   2. there is a bound $\Delta$ such that every $\mathsf{NP}$ language reduces to VIG recognition by a polynomial-time many-one reduction whose outputs always encode connected bipartite graphs of maximum degree at most $\Delta$.
--
--   **Formalization Note** Algorithms are deterministic finite multi-stack Turing machines (Mathlib's `TM2`) with Boolean input and output alphabets, counted in machine steps. Graphs are encoded as the vertex count $n$ in unary, a separator, and the row-major adjacency matrix; 3-CNF formulas use the binary encoding of the published `rsg_recognition_core` module. Since variable indices can be arbitrarily large, every $3$-SAT bound carries a factor polynomial in the input length $|w|$, and $s+1$ replaces $s$ so that the bounds are positive at $s=0$.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Theorem 4.1 (p. 9)

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity

open RSGRecognition

namespace RSGPaper

theorem thm_4_1_vig_np_complete :
    InNP vigLanguage ∧
      ∃ Δ : ℕ, NPHardOn (fun w => ∃ (n : ℕ) (G : SimpleGraph (Fin n))
          (adj : DecidableRel G.Adj), w = graphWord G adj ∧ G.Connected ∧ G.IsBipartite ∧
            ∀ v, (G.neighborSet v).ncard ≤ Δ) vigLanguage := by sorry

end RSGPaper
