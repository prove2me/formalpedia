-- Prove2me | Theorems.hex_df.hex_ae.Thm_RSGPaper_thm_5_2_fourth_root_reduction
-- name    : RSGPaper.thm_5_2_fourth_root_reduction
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-28T23:29:23.433736+00:00
-- url     : https://prove2.me/theorems/dfaeb465-c0d8-5f2a-a515-96b454e781f9
-- title:
--   Fourth-root reduction from 3-SAT to RSG recognition
-- statement:
--   Let $s$ count the variables plus clauses of a $3$-CNF formula $\varphi$. There is a constant $C$ and two deterministic algorithms that, on the encoding $w$ of $\varphi$, run within $2^{C(s+1)^{1/4}}(|w|+1)^C$ steps and output
--
--   1. a connected, vertex-transitive, bipartite simple graph $G$ on $n\le 2^{C(s+1)^{1/4}}$ vertices, and
--   2. a binary chart on $V(G)$ together with a list of permutations,
--
--   such that
--
--   - $G$ is a Riemannian symmetric graph if and only if $\varphi$ is satisfiable;
--   - $G$ has no nontrivial modules;
--   - $\operatorname{Aut}(G)$ is a $2$-group of nilpotency class at most four;
--   - $G$ admits a compatible vertex system and a compatible edge system;
--   - the chart allows every automorphism of $G$, and the listed permutations generate $\operatorname{Aut}(G)$.
--
--   This reduction drives the conditional lower bound of Corollary 5.4.
--
--   **Formalization Note** Algorithms are deterministic finite multi-stack Turing machines (Mathlib's `TM2`) with Boolean input and output alphabets, counted in machine steps. Graphs are encoded as the vertex count $n$ in unary, a separator, and the row-major adjacency matrix; 3-CNF formulas use the binary encoding of the published `rsg_recognition_core` module. Since variable indices can be arbitrarily large, every $3$-SAT bound carries a factor polynomial in the input length $|w|$, and $s+1$ replaces $s$ so that the bounds are positive at $s=0$. Nilpotency class at most four is expressed as $Z_4(\operatorname{Aut}(G))=\operatorname{Aut}(G)$ for the upper central series.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs: Structure, Classification and Computational Complexity, manuscript (ETH Zürich), 27 November 2026, Theorem 5.2 (p. 9)

import Definitions.hex_c3.hex_dd.Def_rsg_paper_complexity
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent

open RSGRecognition

namespace RSGPaper

theorem thm_5_2_fourth_root_reduction :
    ∃ (C : ℕ) (M₁ M₂ : Turing.TM2ComputableAux Bool Bool) (reduce supply : Word → Word),
      ∀ φ : Formula,
        let T : ℝ := (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) *
          (((formulaWord φ).length : ℝ) + 1) ^ C
        RunsWithin id M₁ reduce (formulaWord φ) T ∧
        RunsWithin id M₂ supply (formulaWord φ) T ∧
        ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : DecidableRel G.Adj)
          (ch : BinaryChart (Fin n)) (gens : List (Equiv.Perm (Fin n))),
          reduce (formulaWord φ) = graphWord G adj ∧
          supply (formulaWord φ) = chartWord ch ++ permsWord gens ∧
          (n : ℝ) ≤ (2 : ℝ) ^ ((C : ℝ) * ((formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
          G.Connected ∧ IsVertexTransitive G ∧ G.IsBipartite ∧
          (IsRSG G ↔ Satisfiable φ) ∧
          NoNontrivialModule G ∧
          IsPGroup 2 (GraphAut G) ∧ upperCentralSeries (GraphAut G) 4 = ⊤ ∧
          HasSystem G IndexKind.vertex ∧ HasSystem G IndexKind.edge ∧
          (∀ g ∈ GraphAut G, InChart ch g) ∧
          Subgroup.closure {g | g ∈ gens} = GraphAut G := by sorry

end RSGPaper
