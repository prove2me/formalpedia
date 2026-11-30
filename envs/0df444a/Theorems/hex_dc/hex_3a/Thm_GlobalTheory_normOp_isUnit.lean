-- Prove2me | Theorems.hex_dc.hex_3a.Thm_GlobalTheory_normOp_isUnit
-- name    : GlobalTheory.normOp_isUnit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:34:04.675011+00:00
-- url     : https://prove2.me/theorems/dc3a5e6b-0fe4-4c29-8334-7d5b2f99d704
-- title:
--   Global Theory: norm Op is Unit
-- statement:
--   The Global Theory construction uses the norm Op is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColemanNormOperatorIterateSuccCongrFrobenius.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColemanNormOperatorIterateSuccCongrFrobenius.lean#L10-L13

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpCongrStatement
import Definitions.hex_34.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpFrobStatement
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorPowerSeriesCoeffAutMapCommStatement
import Definitions.hex_0f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorIterateSuccCongrFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory

theorem GlobalTheory.normOp_isUnit {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] {h : PowerSeries R} (hu : IsUnit h) :
    IsUnit (normOp p h) := by sorry
