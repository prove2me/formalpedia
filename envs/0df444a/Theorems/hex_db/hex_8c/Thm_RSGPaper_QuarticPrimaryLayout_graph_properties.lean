-- Prove2me | Theorems.hex_db.hex_8c.Thm_RSGPaper_QuarticPrimaryLayout_graph_properties
-- name    : RSGPaper.QuarticPrimaryLayout.graph_properties
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T18:06:02.622557+00:00
-- url     : https://prove2.me/theorems/db8c74ea-fe0a-5ead-8fe1-23cdd55a23c6
-- title:
--   Graph properties of the primary layout
-- statement:
--   For a channel layout with the stated spare dimensions and high clause coordinates, the primary rules give the structural and span guarantees for the underlying colored graph.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticPrimaryLayout.graph_properties :
∀ {D R T M : RSGPaper.QuarticGraphSteps.Channel → ℕ}
  (layout : (j : RSGPaper.QuarticGraphSteps.Channel) → RSGPaper.QuarticPrimaryLayout.Layout (D j) (R j) (T j) (M j)),
  (∀ (j : RSGPaper.QuarticGraphSteps.Channel), 2 ≤ M j) →
    ∀ (clauses : Set ((j : RSGPaper.QuarticGraphSteps.Channel) → RSGPaper.Pos (D j)))
      (clauseHigh :
        ∀ a ∈ clauses,
          ∀ (j : RSGPaper.QuarticGraphSteps.Channel), (RSGPaper.QuarticPrimaryLayout.high (layout j)) (a j) = 1)
      (guards :
        (j : RSGPaper.QuarticGraphSteps.Channel) →
          Bool →
            RSGPaper.Pos (D j) →
              List
                ((RSGPaper.Lab (R j) →ₗ[RSGPaper.QuarticGraphSteps.Bit] RSGPaper.QuarticGraphSteps.Bit) ×
                  RSGPaper.QuarticGraphSteps.Bit)),
      have C := RSGPaper.QuarticPrimaryLayout.rules layout clauses clauseHigh guards;
      have G := RSGPaper.ColorRemovalAutomorphisms.baseGraph (RSGPaper.QuarticPalette.palette C);
      G.Connected ∧
        G.IsBipartite ∧
          ∀ g ∈ RSGPaper.ColorRemovalAction.colored (RSGPaper.QuarticPalette.palette C),
            RSGPaper.InChart (RSGPaper.QuarticColoredChart.chart D R) g := by sorry
