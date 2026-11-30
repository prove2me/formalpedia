-- Prove2me | Theorems.hex_ff.hex_c7.Thm_PositivityTheory_Rg_Sw_AbsSt_Vac_continuous_hLoc
-- name    : PositivityTheory.Rg.Sw.AbsSt.Vac.continuous_hLoc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:19:00.78745+00:00
-- url     : https://prove2.me/theorems/ffc7823c-16a9-5c07-beb5-71e29c7864e0
-- title:
--   Vac: continuous h Loc
-- statement:
--   The Vac construction uses the continuous h Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ContinuousSecondCayleyBlockMapBis.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ContinuousSecondCayleyBlockMapBis.lean#L43-L45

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

theorem PositivityTheory.Rg.Sw.AbsSt.Vac.continuous_hLoc (hD : CayleyBlocksInvertible) : Continuous (hLoc (n := n)) := by sorry
