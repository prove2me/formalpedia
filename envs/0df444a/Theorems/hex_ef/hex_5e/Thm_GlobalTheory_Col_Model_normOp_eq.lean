-- Prove2me | Theorems.hex_ef.hex_5e.Thm_GlobalTheory_Col_Model_normOp_eq
-- name    : GlobalTheory.Col.Model.normOp_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:46:51.829419+00:00
-- url     : https://prove2.me/theorems/ef5ea0c5-239e-4ec7-a232-d408683b6b6d
-- title:
--   Model: norm Op eq
-- statement:
--   The Model construction uses the norm Op eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L323-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/FrobLiftWittClosure.lean#L323-L323

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_4a.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FrobLiftWittClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.Model
open GlobalTheory.Col
variable {R : Type} [CommRing R] (p : ℕ) [hp : Fact p.Prime]

theorem GlobalTheory.Col.Model.normOp_eq (h : PowerSeries R) : normOp p h = Algebra.norm (PowerSeries R) (S := Up R p) h := by sorry
