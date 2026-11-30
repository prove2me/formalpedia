-- Prove2me | Theorems.hex_df.hex_e5.Thm_BN_inner_offEdge_cliqueGram
-- name    : BN.inner_offEdge_cliqueGram
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:20:59.145364+00:00
-- url     : https://prove2.me/theorems/dfe50518-3b57-5cba-8b5a-1b705c293cfb
-- title:
--   BN: inner off Edge clique Gram
-- statement:
--   **CG09.** Off-edge mass of the clique Gram matrix is `1`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L406-L438
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Conic.lean#L406-L438

import Definitions.hex_69.hex_4a.Def_BN_Basic_Graph
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
set_option autoImplicit true
open BN
open Matrix Set Submodule
open scoped Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false

theorem BN.inner_offEdge_cliqueGram {s : Finset V} (hs : G.IsClique (s : Set V))
    (hne : s.Nonempty) :
    inner (offEdgeMatrix G) (cliqueGram s ⊙ cliqueGram s) = 1 := by sorry
