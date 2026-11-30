-- Prove2me | Theorems.hex_e4.hex_57.Thm_GlobalTheory_T_flat_of_completion_flat
-- name    : GlobalTheory.T.flat_of_completion_flat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:35:13.080361+00:00
-- url     : https://prove2.me/theorems/e45749f7-57b4-4065-abad-d1a94f47a54e
-- title:
--   T: flat of completion flat
-- statement:
--   The T construction uses the flat of completion flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatOfCompletionFlatStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FlatOfCompletionFlatStatement.lean#L6-L7

import Mathlib
import Definitions.hex_64.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatOfCompletionFlat
import Mathlib
import Definitions.hex_52.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlatOfCompletionFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flat_of_completion_flat : ∀ {A R : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [CommRing R] (ψ : AdicCompletion (maximalIdeal A) A →+* R), ψ.Finite → (ψ.comp (algebraMap A (AdicCompletion (maximalIdeal A) A))).Flat → ψ.Flat := by sorry
