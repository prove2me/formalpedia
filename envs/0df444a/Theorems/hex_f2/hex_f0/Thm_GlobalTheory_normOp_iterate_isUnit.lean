-- Prove2me | Theorems.hex_f2.hex_f0.Thm_GlobalTheory_normOp_iterate_isUnit
-- name    : GlobalTheory.normOp_iterate_isUnit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:45.954662+00:00
-- url     : https://prove2.me/theorems/f2f0ee8d-9e4c-4292-9cd4-09f33e21ded8
-- title:
--   Global Theory: norm Op iterate is Unit
-- statement:
--   The Global Theory construction uses the norm Op iterate is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColemanNormOperatorIterateSuccCongrFrobenius.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ColemanNormOperatorIterateSuccCongrFrobenius.lean#L15-L19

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

theorem GlobalTheory.normOp_iterate_isUnit {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime] {h : PowerSeries R} (hu : IsUnit h)
    (j : ℕ) : IsUnit ((normOp p)^[j] h) := by sorry
