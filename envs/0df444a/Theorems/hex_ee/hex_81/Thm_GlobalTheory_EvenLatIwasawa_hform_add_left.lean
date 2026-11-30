-- Prove2me | Theorems.hex_ee.hex_81.Thm_GlobalTheory_EvenLatIwasawa_hform_add_left
-- name    : GlobalTheory.EvenLatIwasawa.hform_add_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:58:14.825192+00:00
-- url     : https://prove2.me/theorems/ee81af20-c2ad-45ab-94d5-462b3f935cbd
-- title:
--   Even Lat Iwasawa: hform add left
-- statement:
--   The Even Lat Iwasawa construction uses the hform add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L20-L21

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_94.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIsCompactStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.UG
open GlobalTheory GlobalTheory.EvenLatIwasawa
variable {A : Type} [CommRing A] {n : ℕ} {σ : A →+* A} {J : Matrix (Fin n) (Fin n) A}

theorem GlobalTheory.EvenLatIwasawa.hform_add_left (u v w : Fin n → A) : hform σ J (u + v) w = hform σ J u w + hform σ J v w := by sorry
