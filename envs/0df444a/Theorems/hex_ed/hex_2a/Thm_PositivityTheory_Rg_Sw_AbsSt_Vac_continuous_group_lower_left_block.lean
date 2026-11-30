-- Prove2me | Theorems.hex_ed.hex_2a.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_continuous_group_lower_left_block
-- name    : PositivityTheory.Rg.Sw.AbsSt.Vac.continuous_group_lower_left_block
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:18:59.183588+00:00
-- url     : https://prove2.me/theorems/ed2a1aea-08b1-5529-9d94-50df923fa592
-- title:
--   Vac: continuous group lower left block
-- statement:
--   The Vac construction uses the continuous group lower left block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ContinuousSecondCayleyBlockMapBis.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ContinuousSecondCayleyBlockMapBis.lean#L18-L19

import Mathlib
import Definitions.hex_ee.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BanachHol
import Definitions.hex_9c.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ContinuousSecondCayleyBlockMapBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Matrix
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.Vac
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.Vac.continuous_group_lower_left_block : Continuous (fun g : GR n => (mR g).toBlocks₂₁) := by sorry
