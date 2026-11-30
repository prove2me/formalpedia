-- Prove2me | Theorems.hex_f0.hex_0d.Thm_P2M_FubiniStudyChowHeightFormula__Adr_ser_add_70dce313192d
-- name    : P2M_FubiniStudyChowHeightFormula__Adr_ser_add_70dce313192d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:08:15.722125+00:00
-- url     : https://prove2.me/theorems/f00d720e-4156-5b3b-99ce-d231d3cb27e7
-- title:
--   P2 M Fubini Study Chow Height Formula  Adr ser add 70dce313192d: P2 M Fubini Study Chow Height Formula  Adr ser add 70dce313192d
-- statement:
--   The P2 M Fubini Study Chow Height Formula  Adr ser add 70dce313192d construction uses the P2 M Fubini Study Chow Height Formula  Adr ser add 70dce313192d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/PreOfGens.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/PreOfGens.lean#L22-L31

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Definitions.hex_ce.hex_50.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_PreOfGens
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
open PowerSeries Finset
variable {B : Type} [CommRing B]

theorem P2M_FubiniStudyChowHeightFormula__Adr_ser_add_70dce313192d {g : ℕ → B} (hmul : ∀ m n, g m * g n = ((m + n).choose m : B) * g (m + n)) (a b : B) :
    ser g (a + b) = ser g a * ser g b := by sorry

alias «FubiniStudyChowHeightFormula₂».«Adr».«ser_add» := P2M_FubiniStudyChowHeightFormula__Adr_ser_add_70dce313192d
