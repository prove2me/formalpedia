-- Prove2me | Theorems.hex_e8.hex_31.Thm_P2M_GlobalTheory_EvenLatIwasawa_smul_mem__24ae9caf18c8
-- name    : P2M_GlobalTheory_EvenLatIwasawa_smul_mem__24ae9caf18c8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:57:58.326896+00:00
-- url     : https://prove2.me/theorems/e8311682-1000-4fdf-8eb2-c9576c4f619b
-- title:
--   P2 M Global Theory Even Lat Iwasawa smul mem  24ae9caf18c8: P2 M Global Theory Even Lat Iwasawa smul mem  24ae9caf18c8
-- statement:
--   The P2 M Global Theory Even Lat Iwasawa smul mem  24ae9caf18c8 construction uses the P2 M Global Theory Even Lat Iwasawa smul mem  24ae9caf18c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L55-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L55-L55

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
variable {R : Subring A} {L : Submodule R (Fin n → A)}

theorem P2M_GlobalTheory_EvenLatIwasawa_smul_mem__24ae9caf18c8 {a : A} (ha : a ∈ R) {v : Fin n → A} (hv : v ∈ L) : a • v ∈ L := by sorry

alias «GlobalTheory».«EvenLatIwasawa».«smul_mem'» := P2M_GlobalTheory_EvenLatIwasawa_smul_mem__24ae9caf18c8
