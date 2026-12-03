-- Prove2me | Theorems.hex_fe.hex_60.Thm_P2M_GlobalTheory_CrisMaps__B_phiA_df6bd559ca39
-- name    : P2M_GlobalTheory_CrisMaps__B_phiA_df6bd559ca39
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:32:18.582483+00:00
-- url     : https://prove2.me/theorems/fe60c09b-f4da-5a95-8364-28ea2d604a3c
-- title:
--   P2 M Global Theory Cris Maps  B phi A df6bd559ca39: P2 M Global Theory Cris Maps  B phi A df6bd559ca39
-- statement:
--   The P2 M Global Theory Cris Maps  B phi A df6bd559ca39 construction uses the P2 M Global Theory Cris Maps  B phi A df6bd559ca39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMapsLoc.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/CrystallinePeriods/CrisMapsLoc.lean#L26-L28

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_4e.hex_4f.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMaps
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_65.hex_fa.Def_Development_AbelianVarietyTheory_CrystallinePeriods_CrisMapsLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CrisMaps
open Formalism GlobalTheory.MemLoc
open scoped Formalism.Per
variable {l : ℕ} [Fact l.Prime]

theorem P2M_GlobalTheory_CrisMaps__B_phiA_df6bd559ca39 (l : ℕ) [Fact l.Prime] (x : Per.Acris l) :
    Per.φB l (algebraMap (Per.Acris l) (Per.Bcris l) x) = algebraMap (Per.Acris l) (Per.Bcris l) (phiA l x) := by sorry

alias «GlobalTheory».«CrisMaps».«φB_phiA» := P2M_GlobalTheory_CrisMaps__B_phiA_df6bd559ca39
