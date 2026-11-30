-- Prove2me | Theorems.hex_f3.hex_e8.Thm_GlobalTheory_ringHom_dualNumber_snd_eq_zero
-- name    : GlobalTheory.ringHom_dualNumber_snd_eq_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:35:09.412803+00:00
-- url     : https://prove2.me/theorems/f3e89528-2bb0-4d65-928d-e355579dd75e
-- title:
--   Global Theory: ring Hom dual Number snd eq zero
-- statement:
--   The Global Theory construction uses the ring Hom dual Number snd eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomDualNumberSndEqZero.lean#L7-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingHomDualNumberSndEqZero.lean#L7-L38

import Mathlib
import Definitions.hex_5b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomDualNumberSndEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial

theorem GlobalTheory.ringHom_dualNumber_snd_eq_zero (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F]
    {R : Type} [CommRing R] (φ : F →+* DualNumber R) (a : F) : (φ a).snd = 0 := by sorry
