-- Prove2me | Theorems.hex_dd.hex_10.Thm_GlobalTheory_EvenLatIwasawa_hform_mulVec
-- name    : GlobalTheory.EvenLatIwasawa.hform_mulVec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:58:16.136618+00:00
-- url     : https://prove2.me/theorems/dd10a2b1-82e7-5f6d-ac2e-56b4a4e168cd
-- title:
--   Even Lat Iwasawa: hform mul Vec
-- statement:
--   The Even Lat Iwasawa construction uses the hform mul Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L32-L36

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

theorem GlobalTheory.EvenLatIwasawa.hform_mulVec (M : Matrix (Fin n) (Fin n) A) (u v : Fin n → A) :
    hform σ J (M *ᵥ u) (M *ᵥ v) = hform σ (cT σ M * J * M) u v := by sorry
