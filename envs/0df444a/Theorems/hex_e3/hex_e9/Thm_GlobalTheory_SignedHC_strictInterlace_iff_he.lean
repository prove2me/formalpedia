-- Prove2me | Theorems.hex_e3.hex_e9.Thm_GlobalTheory_SignedHC_strictInterlace_iff_he
-- name    : GlobalTheory.SignedHC.strictInterlace_iff_he
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:18.338203+00:00
-- url     : https://prove2.me/theorems/e3e943cb-af5f-59b7-972e-1fa2a935b13e
-- title:
--   Signed HC: strict Interlace iff he
-- statement:
--   The Signed HC construction uses the strict Interlace iff he property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L711-L728
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L711-L728

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC

theorem GlobalTheory.SignedHC.strictInterlace_iff_he {A B : Finset ℚ} : StrictInterlace A B ↔
    HeInterlace (plus A) (plus B) ∧ A.Nonempty ∧ (∀ y ∈ B, ∃ x ∈ A, y < x) ∧ ∀ y ∈ B, ∃ x ∈ A, x < y := by sorry
