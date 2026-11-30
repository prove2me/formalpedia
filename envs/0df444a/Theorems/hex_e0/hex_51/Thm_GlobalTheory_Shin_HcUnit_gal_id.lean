-- Prove2me | Theorems.hex_e0.hex_51.Thm_GlobalTheory_Shin_HcUnit_gal_id
-- name    : GlobalTheory.Shin.HcUnit.gal_id
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:06:58.026297+00:00
-- url     : https://prove2.me/theorems/e0516735-1641-5692-8f46-e4701845bfcf
-- title:
--   Hc Unit: gal id
-- statement:
--   The Hc Unit construction uses the gal id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLOneLeftRightUnit.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarishChandraInductionGLOneLeftRightUnit.lean#L38-L40

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_fe.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarishChandraInductionGLOneLeftRightUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.HcUnit
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
variable {F : Type} [Field F]

theorem GlobalTheory.Shin.HcUnit.gal_id {n : ℕ} (y : GL (Fin n) F) : gal (RingHom.id F) n y = y := by sorry
