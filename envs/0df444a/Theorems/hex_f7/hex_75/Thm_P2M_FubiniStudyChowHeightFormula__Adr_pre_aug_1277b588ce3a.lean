-- Prove2me | Theorems.hex_f7.hex_75.Thm_P2M_FubiniStudyChowHeightFormula__Adr_pre_aug_1277b588ce3a
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_pre_aug_1277b588ce3a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:06.751268+00:00
-- url     : https://prove2.me/theorems/f775edd3-89fb-5223-b8e2-4b0643324225
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr pre aug 1277b588ce3a: P2 M Fubini Study Chow Height Formula  Adr pre aug 1277b588ce3a
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr pre aug 1277b588ce3a construction uses the P2 M Fubini Study Chow Height Formula  Adr pre aug 1277b588ce3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ChooseFac.lean#L217-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/ChooseFac.lean#L217-L348

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_ce.hex_50.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_PreOfGens
import Definitions.hex_7e.hex_51.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ExistsLiftAndAug
import Definitions.hex_b5.hex_5a.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_ChooseFac
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open DividedPowers GlobalTheory.Cris GlobalTheory.PDA
open FubiniStudyChowHeightFormula₂ FubiniStudyChowHeightFormula₂.Adr
open PowerSeries
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_pre_aug_1277b588ce3a (B : Type) [CommRing B] (Q : PDPoly B) : ∃ η : ℕ → Q.P → Q.P, IsPreDP Q.aug η ∧
    ∀ n k : ℕ, η n (Q.e (k + 1)) = (n.uniformBell (k + 1) : Q.P) * Q.e (n * (k + 1)) := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«pre_aug» := P2M_FubiniStudyChowHeightFormula__Adr_pre_aug_1277b588ce3a
