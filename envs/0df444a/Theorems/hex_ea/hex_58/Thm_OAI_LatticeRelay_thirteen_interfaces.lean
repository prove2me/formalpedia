-- Prove2me | Theorems.hex_ea.hex_58.Thm_OAI_LatticeRelay_thirteen_interfaces
-- name    : OAI.LatticeRelay.thirteen_interfaces
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-18T19:38:14.226015+00:00
-- url     : https://prove2.me/theorems/ea5830c5-18a1-4c79-9b08-0c41cd585f24
-- title:
--   Consecutive relay rectangles have interfaces
-- statement:
--   In $\mathbb Z^3$, $\mathrm{Rect}(c,w)=\{x:|x_i-c_i|\le w_i\}$, and a quarter-face of the cube of size $s$ around $u$ lies in a face plane $x_h=u_h\pm s$ with the other coordinates in half-ranges of length $s$; inward signs point towards $0$. Let $R>0$ and $100(R+1)<r$. For each of the $13$ steps $i<13$ of the relay route, every point $u$ of the $R$-expansion of the $i$-th route rectangle is the centre of a cube of size $s\in\{2r,2r+1,10r\}$ inside the prism, one of whose quarter-faces lies in the next route rectangle:
--   $$
--   \Lambda_s(u)\subseteq\text{prism},\qquad \mathrm{QF}(u,s,h,\sigma)\subseteq P_{i+1}.
--   $$
--
--   Each step of the route can therefore be crossed with high probability.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/CriticalZ3/Relay.lean#L238-L271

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

open OAI OAI.LatticeRelay
open _root_.MeasureTheory ProbabilityTheory Classical Filter Topology
open scoped ENNReal BigOperators Matrix
open Set

theorem OAI.LatticeRelay.thirteen_interfaces {r R : ℤ} (hR : 0 < R) (hr : 100*(R+1) < r)
    {i : ℕ} (hi : i < 13) :
    HasInterface r R (routeCenter r i) (routeWidths r R i) (P r R (i+1)) := by sorry
