-- Prove2me | Theorems.hex_e7.hex_40.Thm_GlobalTheory_CyclotomicQExpansion_Api_cm_add
-- name    : GlobalTheory.CyclotomicQExpansion.Api.cm_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:23:03.886849+00:00
-- url     : https://prove2.me/theorems/e740ae1c-7bfd-4374-b01c-e97722ea21d1
-- title:
--   Api: cm add
-- statement:
--   The Api construction uses the cm add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsRootOfIsAlgClosed.lean#L40-L41

import Mathlib
import Definitions.hex_d2.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Letter
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open GlobalTheory GlobalTheory.CyclotomicQExpansion
open GlobalTheory.KZ
variable {R : Type*} [CommRing R]
open GlobalTheory.CyclotomicQExpansion.Api

theorem GlobalTheory.CyclotomicQExpansion.Api.cm_add (c : ℚ → R) (φ ψ : HahnSeries ℚ R) : cm c (φ + ψ) = cm c φ + cm c ψ := by sorry
