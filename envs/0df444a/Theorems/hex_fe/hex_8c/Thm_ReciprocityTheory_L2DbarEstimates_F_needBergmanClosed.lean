-- Prove2me | Theorems.hex_fe.hex_8c.Thm_ReciprocityTheory_L2DbarEstimates_F_needBergmanClosed
-- name    : ReciprocityTheory.L2DbarEstimates.F.needBergmanClosed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:08:39.171374+00:00
-- url     : https://prove2.me/theorems/fe8ce9a4-1f8e-5e15-a59b-55d1a78c08e7
-- title:
--   F: need Bergman Closed
-- statement:
--   The F construction uses the need Bergman Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/Closed.lean#L26-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/HormanderEstimate/Closed.lean#L26-L59

import Definitions.hex_e5.hex_15.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedCoreOfRegM
import Definitions.hex_d9.hex_43.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_ClosedEval
import Definitions.hex_9b.hex_c7.Def_ReciprocityTheory_L2DbarEstimates_HormanderEstimate_Closed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.F
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section

theorem ReciprocityTheory.L2DbarEstimates.F.needBergmanClosed (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (hReg : RegMStatement n M) :
    H.NeedBergmanClosed n M := by sorry
