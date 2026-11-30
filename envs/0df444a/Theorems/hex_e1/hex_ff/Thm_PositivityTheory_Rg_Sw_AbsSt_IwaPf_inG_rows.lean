-- Prove2me | Theorems.hex_e1.hex_ff.Thm_PositivityTheory_Rg_Sw_AbsSt_IwaPf_inG_rows
-- name    : PositivityTheory.Rg.Sw.AbsSt.IwaPf.inG_rows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:12:16.881917+00:00
-- url     : https://prove2.me/theorems/e1ff51f7-fb60-54fa-9d3a-8d9af7b6e5f8
-- title:
--   Iwa Pf: in G rows
-- statement:
--   The Iwa Pf construction uses the in G rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/InGBlocks.lean#L36-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/InGBlocks.lean#L36-L47

import Mathlib
import Definitions.hex_ba.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_VacOut
import Definitions.hex_79.hex_0c.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_InGBlocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.IwaPf
open PositivityTheory.Rg.Sw
variable {n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.IwaPf.inG_rows (g : M2 n) (h : InG g) : g * JJ n * gᴴ = JJ n := by sorry
