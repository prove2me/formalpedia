-- Prove2me | Theorems.hex_f1.hex_c9.Thm_PositivityTheory_Rg_Sw_HSt_LoweringDerivative_inG_of_inK
-- name    : PositivityTheory.Rg.Sw.HSt.LoweringDerivative.inG_of_inK
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:48:07.136063+00:00
-- url     : https://prove2.me/theorems/f1c90a13-0185-5eec-9bb2-f137e73a67f8
-- title:
--   Lowering Derivative: in G of in K
-- statement:
--   The Lowering Derivative construction uses the in G of in K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/DetSecondCayleyBlockNe.lean#L92-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/DetSecondCayleyBlockNe.lean#L92-L92

import Definitions.hex_cd.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LoweringDerivativeVacuum
import Definitions.hex_20.hex_64.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DetSecondCayleyBlockNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.LoweringDerivative
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.HSt.LoweringDerivative.inG_of_inK {g : M2 n} (h : InK g) : InG g := by sorry
