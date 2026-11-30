-- Prove2me | Theorems.hex_f3.hex_4a.Thm_RSGPaper_quartic_finite_sat_graph
-- name    : RSGPaper.quartic_finite_sat_graph
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:16:46.99293+00:00
-- url     : https://prove2.me/theorems/f34acc2f-e934-5f00-98f8-0f4bb8f03230
-- title:
--   Finite fourth-root graph reduction from 3-SAT
-- statement:
--   Every 3-SAT formula has a finite connected, vertex-transitive, prime bipartite graph that is Riemannian symmetric exactly when the formula is satisfiable. The graph admits separate compatible vertex and edge systems. Its full automorphism group is a 2-group of nilpotency class at most four and acts in a binary chart. For formula size N it has at least two and at most $2^{829601(N+1)^{1/4}}$ vertices.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Theorem 5.2 and Appendix A.5, https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.quartic_finite_sat_graph :
∀ (φ : RSGRecognition.Formula),
  ∃ (U : Type) (finite : Fintype U) (G : SimpleGraph U) (ch : RSGPaper.BinaryChart U),
    have n := @Fintype.card U finite;
    2 ≤ n ∧
      (n : ℝ) ≤ (2 : ℝ) ^ (829601 * ((RSGPaper.formulaSize φ : ℝ) + 1) ^ (1 / 4 : ℝ)) ∧
        G.Connected ∧
          RSGPaper.IsVertexTransitive G ∧
            G.IsBipartite ∧
              RSGPaper.NoNontrivialModule G ∧
                IsPGroup 2 ↥(RSGRecognition.GraphAut G) ∧
                  Subgroup.upperCentralSeries (↥(RSGRecognition.GraphAut G)) 4 = ⊤ ∧
                    RSGPaper.HasSystem G RSGPaper.IndexKind.vertex ∧
                      RSGPaper.HasSystem G RSGPaper.IndexKind.edge ∧
                        (∀ g ∈ RSGRecognition.GraphAut G, RSGPaper.InChart ch g) ∧
                          (RSGRecognition.IsRSG G ↔ RSGRecognition.Satisfiable φ) := by sorry
