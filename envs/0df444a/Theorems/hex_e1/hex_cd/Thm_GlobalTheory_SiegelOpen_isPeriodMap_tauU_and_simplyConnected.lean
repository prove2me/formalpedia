-- Prove2me | Theorems.hex_e1.hex_cd.Thm_GlobalTheory_SiegelOpen_isPeriodMap_tauU_and_simplyConnected
-- name    : GlobalTheory.SiegelOpen.isPeriodMap_tauU_and_simplyConnected
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:06:27.66578+00:00
-- url     : https://prove2.me/theorems/e1cd6bdc-43c9-49e7-ba39-591bd8d93397
-- title:
--   Siegel Open: is Period Map tau U and simply Connected
-- statement:
--   The Siegel Open construction uses the is Period Map tau U and simply Connected property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPeriodMapSimplyConnected.lean#L54-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelPeriodMapSimplyConnected.lean#L54-L57

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_91.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelPeriodMapSimplyConnected
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SiegelOpen
open GlobalTheory

theorem GlobalTheory.SiegelOpen.isPeriodMap_tauU_and_simplyConnected :
    ∀ g : ℕ, IsPeriodMap (siegel g) tauU ∧ SimplyConnectedSpace (siegel g) := by sorry
