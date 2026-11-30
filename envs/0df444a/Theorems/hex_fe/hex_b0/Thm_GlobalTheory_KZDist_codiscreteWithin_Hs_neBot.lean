-- Prove2me | Theorems.hex_fe.hex_b0.Thm_GlobalTheory_KZDist_codiscreteWithin_Hs_neBot
-- name    : GlobalTheory.KZDist.codiscreteWithin_Hs_neBot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:27:59.111303+00:00
-- url     : https://prove2.me/theorems/feb0b234-a9f4-4402-9421-38e15a33a989
-- title:
--   KZDist: codiscrete Within Hs ne Bot
-- statement:
--   The KZDist construction uses the codiscrete Within Hs ne Bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAdmissibleSmoothingFactorDividedIndices.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAdmissibleSmoothingFactorDividedIndices.lean#L27-L36

import Mathlib
import Definitions.hex_50.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SgC
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_ba.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SgDistribution
import Definitions.hex_b7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelUnitInTowerAnEqSiegelUnitOnComplexStatement
import Definitions.hex_b7.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAdmissibleSmoothingFactorDividedIndices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups
open GlobalTheory.KZ GlobalTheory.Sieg
noncomputable section
open GlobalTheory GlobalTheory.KZDist

theorem GlobalTheory.KZDist.codiscreteWithin_Hs_neBot : (Filter.codiscreteWithin Hs).NeBot := by sorry
