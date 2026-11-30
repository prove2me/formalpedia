-- Prove2me | Theorems.hex_ee.hex_71.Thm_GlobalTheory_EvenLatIwasawa_mem_UJ_of
-- name    : GlobalTheory.EvenLatIwasawa.mem_UJ_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:32:06.949331+00:00
-- url     : https://prove2.me/theorems/ee714613-810c-44bb-b96f-bdbab5bc0ecc
-- title:
--   Even Lat Iwasawa: mem UJ of
-- statement:
--   The Even Lat Iwasawa construction uses the mem UJ of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsOpenIsCompactStab.lean#L42-L51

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

theorem GlobalTheory.EvenLatIwasawa.mem_UJ_of {k : GL (Fin n) A} (h : ∀ u v, hform σ J (k.1 *ᵥ u) (k.1 *ᵥ v) = hform σ J u v) : k ∈ UJ σ J := by sorry
