-- Prove2me | Theorems.hex_e8.hex_b9.Thm_GlobalTheory_AICIff_aic_iff
-- name    : GlobalTheory.AICIff.aic_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T10:25:10.600955+00:00
-- url     : https://prove2.me/theorems/e8b9d038-0953-594b-84fb-39c4c6a43865
-- title:
--   AICIff: aic iff
-- statement:
--   The AICIff construction uses the aic iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicPolynomialsHaveRootsIffIntegrallyClosedAlgC.lean#L33-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MonicPolynomialsHaveRootsIffIntegrallyClosedAlgC.lean#L33-L78

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_b5.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicPolynomialsHaveRootsIffIntegrallyClosedAlgC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
open GlobalTheory GlobalTheory.AICIff
open Polynomial

theorem GlobalTheory.AICIff.aic_iff : ∀ (D : Type) [CommRing D] [IsDomain D],
    AIC D ↔ (IsIntegrallyClosed D ∧ IsAlgClosed (FractionRing D)) := by sorry
