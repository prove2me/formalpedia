-- Prove2me | Theorems.hex_f5.hex_b8.Thm_PositivityTheory_Rg_Sw_AbsSt_secDer_of
-- name    : PositivityTheory.Rg.Sw.AbsSt.secDer_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:16:55.3316+00:00
-- url     : https://prove2.me/theorems/f5b8dad4-bcc4-5dd3-8073-7d3f35de73a5
-- title:
--   Abs St: sec Der of
-- statement:
--   The Abs St construction uses the sec Der of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecDerT.lean#L179-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecDerT.lean#L179-L184

import Mathlib
import Definitions.hex_94.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerF
import Definitions.hex_83.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt.SD

theorem PositivityTheory.Rg.Sw.AbsSt.secDer_of (hN : NDer) (hM : MDer) : SecDer := by sorry
