-- Prove2me | Theorems.hex_e0.hex_2e.Thm_GlobalTheory_adjoinRoot_uniformiser_isDVR
-- name    : GlobalTheory.adjoinRoot_uniformiser_isDVR
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:13:12.113464+00:00
-- url     : https://prove2.me/theorems/e02e6539-54cd-4755-941a-86bdee2621dd
-- title:
--   Global Theory: adjoin Root uniformiser is DVR
-- statement:
--   The Global Theory construction uses the adjoin Root uniformiser is DVR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootUniformiserIsDVR.lean#L10-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootUniformiserIsDVR.lean#L10-L84

import Mathlib
import Definitions.hex_03.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootUniformiserIsDVR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
open GlobalTheory
open Polynomial

theorem GlobalTheory.adjoinRoot_uniformiser_isDVR : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (π : R) (e : ℕ), Irreducible π → 0 < e → ∀ [IsDomain (AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial R))], IsDiscreteValuationRing (AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial R)) := by sorry
