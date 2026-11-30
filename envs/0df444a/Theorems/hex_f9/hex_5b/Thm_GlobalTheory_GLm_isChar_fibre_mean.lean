-- Prove2me | Theorems.hex_f9.hex_5b.Thm_GlobalTheory_GLm_isChar_fibre_mean
-- name    : GlobalTheory.GLm.isChar_fibre_mean
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:52:57.205432+00:00
-- url     : https://prove2.me/theorems/f95bad3d-d4d5-56c4-9d66-bd89263dbf96
-- title:
--   GLm: is Char fibre mean
-- statement:
--   The GLm construction uses the is Char fibre mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCharTraceOfMul.lean#L37-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCharTraceOfMul.lean#L37-L66

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCharTraceOfMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
open GlobalTheory GlobalTheory.GLm

theorem GlobalTheory.GLm.isChar_fibre_mean : ∀ (P M : Type) [Group P] [Fintype P] [Group M] [Fintype M] (π : P →* M) (χ : P → ℂ),
    Function.Surjective π → IsChar χ →
    IsChar (fun m : M => (Nat.card π.ker : ℂ)⁻¹ * ∑ x : P, if π x = m then χ x else 0) := by sorry
