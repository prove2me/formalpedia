-- Prove2me | Theorems.hex_f1.hex_7d.Thm_OAI_CriticalZ3_Coarse_block_disjoint
-- name    : OAI.CriticalZ3.Coarse.block_disjoint
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T19:56:01.822995+00:00
-- url     : https://prove2.me/theorems/f17d8c78-e26e-4608-9074-779f1e2d2189
-- title:
--   Blocks of distinct unprocessed cells are disjoint
-- statement:
--   Coarse blocks at scale $r$: for a planar cell $v$, $Q_r(v)$ is the cube of radius $10r$ around $\bigl((20r+1)v_1,(20r+1)v_2,0\bigr)$; the block bits of $v$ with parent $a$ are the bits of $Q_r(v)$ and (bond model) the interface bonds to $Q_r(a)$; the exposed bits of a set $D$ of cells are the root bits and the blocks of cells in $D$ with their mutual interfaces. For distinct cells $v\ne w$ outside a set $D$ with parents $a,b\in D$, the block bits are disjoint:
--   $$
--   \mathrm{block}(v,a)\cap\mathrm{block}(w,b)=\varnothing .
--   $$
--
--   Hence blocks of different queued cells are revealed independently.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/CriticalZ3/Coarse.lean#L260-L275

import Mathlib
import Definitions.hex_0b.hex_00.Def_CriticalZ3
import Definitions.hex_9b.hex_ae.Def_OAI_Probability_CriticalZ3_Basic
import Definitions.hex_59.hex_02.Def_OAI_Probability_CriticalZ3_ProductCylinder
import Definitions.hex_c7.hex_38.Def_OAI_Probability_CriticalZ3_Symmetry
import Definitions.hex_82.hex_3b.Def_OAI_Probability_CriticalZ3_QuarterFaces
import Definitions.hex_29.hex_59.Def_OAI_Probability_CriticalZ3_Resampling
import Definitions.hex_b6.hex_ae.Def_OAI_Probability_CriticalZ3_HyperedgeComparison
import Definitions.hex_1a.hex_ef.Def_OAI_Probability_CriticalZ3_LatticeGraph
import Definitions.hex_55.hex_67.Def_OAI_Probability_CriticalZ3_BoxGeometry
import Definitions.hex_02.hex_29.Def_OAI_Probability_CriticalZ3_LatticePaths
import Definitions.hex_fc.hex_d7.Def_OAI_Probability_CriticalZ3_EntryLayers
import Definitions.hex_98.hex_2d.Def_OAI_Probability_CriticalZ3_SeedTrials
import Definitions.hex_8e.hex_08.Def_OAI_Probability_CriticalZ3_Conditioning
import Definitions.hex_1b.hex_00.Def_OAI_Probability_CriticalZ3_ConditionalQuality
import Definitions.hex_b3.hex_6b.Def_OAI_Probability_CriticalZ3_TrialCounts
import Definitions.hex_c4.hex_76.Def_OAI_Probability_CriticalZ3_ShellProbability
import Definitions.hex_8d.hex_7d.Def_OAI_Probability_CriticalZ3_SeedQuality
import Definitions.hex_d7.hex_6d.Def_OAI_Probability_CriticalZ3_Scales
import Definitions.hex_a1.hex_ae.Def_OAI_Probability_CriticalZ3_Relay
import Definitions.hex_5c.hex_78.Def_OAI_Probability_CriticalZ3_RelayProbability
import Definitions.hex_69.hex_b1.Def_OAI_Probability_CriticalZ3_FiniteTrails
import Definitions.hex_ba.hex_d1.Def_OAI_Probability_CriticalZ3_PlanarBoundary
import Definitions.hex_1e.hex_d7.Def_OAI_Probability_CriticalZ3_Matching
import Definitions.hex_68.hex_6c.Def_OAI_Probability_CriticalZ3_Peierls
import Definitions.hex_8b.hex_11.Def_OAI_Probability_CriticalZ3_Coarse

open OAI OAI.CriticalZ3 OAI.CriticalZ3.Coarse
open _root_.MeasureTheory ProbabilityTheory Classical Filter Topology Function
open scoped ENNReal BigOperators Matrix
open _root_.MeasureTheory ProbabilityTheory Classical

theorem OAI.CriticalZ3.Coarse.block_disjoint (m : Model) (r : ℕ) {D : Finset Point} {v w a b : Point}
    (hv : v ∉ D) (hw : w ∉ D) (ha : a ∈ D) (hb : b ∈ D) (hvw : v ≠ w) :
    Disjoint (block m r v a) (block m r w b) := by sorry
