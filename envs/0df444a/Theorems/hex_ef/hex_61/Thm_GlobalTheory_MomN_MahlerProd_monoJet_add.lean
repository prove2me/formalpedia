-- Prove2me | Theorems.hex_ef.hex_61.Thm_GlobalTheory_MomN_MahlerProd_monoJet_add
-- name    : GlobalTheory.MomN.MahlerProd.monoJet_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:00:01.340301+00:00
-- url     : https://prove2.me/theorems/ef612186-803a-442b-a900-6a11ab2ae8b1
-- title:
--   Mahler Prod: mono Jet add
-- statement:
--   The Mahler Prod construction uses the mono Jet add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L97-L100

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.MomN.MahlerProd.monoJet_add {κ : Type} [Fintype κ] (v : κ → V) {F G : V → ℂ} (hF : ContDiff ℂ ∞ F)
    (hG : ContDiff ℂ ∞ G) (m : κ →₀ ℕ) :
    monoJet v (fun z => F z + G z) m = monoJet v F m + monoJet v G m := by sorry
