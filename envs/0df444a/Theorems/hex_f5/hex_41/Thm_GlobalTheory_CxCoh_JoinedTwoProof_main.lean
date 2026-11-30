-- Prove2me | Theorems.hex_f5.hex_41.Thm_GlobalTheory_CxCoh_JoinedTwoProof_main
-- name    : GlobalTheory.CxCoh.JoinedTwoProof.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:42:03.348147+00:00
-- url     : https://prove2.me/theorems/f54192a9-6301-41e2-931e-e07699ae5358
-- title:
--   Joined Two Proof: main
-- statement:
--   The Joined Two Proof construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JoinedMapsAgreeCohomologyTwoInstances.lean#L12-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JoinedMapsAgreeCohomologyTwoInstances.lean#L12-L44

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_4a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedMapsAgreeCohomologyTwoInstances
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.JoinedTwoProof
universe a b

theorem GlobalTheory.CxCoh.JoinedTwoProof.main : JoinedTwo.{a, b} := by sorry
