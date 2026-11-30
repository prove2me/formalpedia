-- Prove2me | Theorems.hex_fd.hex_ff.Thm_PositivityTheory_Rg_Sw_AbsSt_SDM_evX_trHQ
-- name    : PositivityTheory.Rg.Sw.AbsSt.SDM.evX_trHQ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:24:13.971355+00:00
-- url     : https://prove2.me/theorems/fdff37fd-434d-59ed-9350-f855905a0995
-- title:
--   SDM: ev X tr HQ
-- statement:
--   The SDM construction uses the ev X tr HQ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecDerMC.lean#L68-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/SecDerMC.lean#L68-L79

import Mathlib
import Definitions.hex_a9.hex_c7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerMB
import Definitions.hex_5a.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HasDerivAtPhi
import Definitions.hex_84.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_SecDerMC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology MvPolynomial
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.SDM
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.AbsSt.DF
variable {m n : ℕ}

theorem PositivityTheory.Rg.Sw.AbsSt.SDM.evX_trHQ (ε : Fin m → Bool) (H : Matrix (Fin n) (Fin n) ℂ) (z : Fin m → Fin n → ℂ) :
    evX (trHQ ε H) z = ∑ a, ∑ j, star (z a j) * mulR H z a j := by sorry
