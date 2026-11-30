-- Prove2me | Theorems.hex_e2.hex_1d.Thm_GlobalTheory_tendsto_appr_padicComplex
-- name    : GlobalTheory.tendsto_appr_padicComplex
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:48:49.647734+00:00
-- url     : https://prove2.me/theorems/e21dcb0e-8bf9-498d-bbe6-a53c0ba02610
-- title:
--   Global Theory: tendsto appr padic Complex
-- statement:
--   The Global Theory construction uses the tendsto appr padic Complex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLinearLimitOfCompatibleFamily.lean#L34-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsLinearLimitOfCompatibleFamily.lean#L34-L49

import Mathlib
import Definitions.hex_66.hex_0c.Def_GroundTheory_PAdicHodge_AxLemma
import Definitions.hex_b5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLinearLimitOfCompatibleFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory

theorem GlobalTheory.tendsto_appr_padicComplex (l : ℕ) [Fact l.Prime] (a : ℤ_[l]) :
    Tendsto (fun n => (((a.appr n : ℕ) : PadicAlgCl l) : ℂ_[l])) atTop
      (𝓝 ((algebraMap ℤ_[l] (PadicAlgCl l) a : PadicAlgCl l) : ℂ_[l])) := by sorry
