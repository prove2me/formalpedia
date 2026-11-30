-- Prove2me | Theorems.hex_dc.hex_38.Thm_OAI_CriticalZ3_LatticeGraph_bondConn_iff_hypergraph
-- name    : OAI.CriticalZ3.LatticeGraph.bondConn_iff_hypergraph
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T19:11:25.465102+00:00
-- url     : https://prove2.me/theorems/dc3886c5-f9cf-4e4a-bb9b-098ae38ca195
-- title:
--   Bond connectivity equals hypergraph connectivity
-- statement:
--   A finite lattice graph $G$ is a finite set of vertices of $\mathbb Z^3$ with finitely many bonds between them; bond percolation on $G$ uses the product law on its bonds. Each bond defines the two-element hyperedge of its endpoints. For every bond configuration $\omega$ and vertices $x,y$ of $G$,
--   $$
--   x\leftrightarrow y\ \text{by open bonds of }G\iff x\leftrightarrow y\ \text{in the bond hypergraph}.
--   $$
--
--   So bond percolation on $G$ is a special case of hypergraph percolation.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/CriticalZ3/LatticeGraph.lean#L118-L142

import Mathlib
import Definitions.hex_0b.hex_00.Def_CriticalZ3
import Definitions.hex_9b.hex_ae.Def_OAI_Probability_CriticalZ3_Basic
import Definitions.hex_59.hex_02.Def_OAI_Probability_CriticalZ3_ProductCylinder
import Definitions.hex_c7.hex_38.Def_OAI_Probability_CriticalZ3_Symmetry
import Definitions.hex_82.hex_3b.Def_OAI_Probability_CriticalZ3_QuarterFaces
import Definitions.hex_29.hex_59.Def_OAI_Probability_CriticalZ3_Resampling
import Definitions.hex_b6.hex_ae.Def_OAI_Probability_CriticalZ3_HyperedgeComparison
import Definitions.hex_1a.hex_ef.Def_OAI_Probability_CriticalZ3_LatticeGraph

open OAI OAI.CriticalZ3 OAI.CriticalZ3.LatticeGraph
open MeasureTheory ProbabilityTheory Classical Filter
open scoped ENNReal BigOperators Matrix
open Classical MeasureTheory ProbabilityTheory
variable (G : LatticeGraph)

theorem OAI.CriticalZ3.LatticeGraph.bondConn_iff_hypergraph (ω : BondConfig) (x y : G.Node) :
    G.BondConn ω x y ↔ HyperedgeComparison.Connected G.hypergraph
      (fun e => ω e.1) ∅ x y := by sorry
