-- Prove2me | Theorems.hex_f0.hex_00.Thm_GlobalTheory_unit_splits_of_projective_faithfullyFlat
-- name    : GlobalTheory.unit_splits_of_projective_faithfullyFlat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:48:25.891956+00:00
-- url     : https://prove2.me/theorems/f000e884-cca3-5b3a-a395-8c6ae221d520
-- title:
--   Global Theory: unit splits of projective faithfully Flat
-- statement:
--   The Global Theory construction uses the unit splits of projective faithfully Flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearSplittingUnitFaithfullyFlat.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearSplittingUnitFaithfullyFlat.lean#L7-L35

import Mathlib
import Definitions.hex_cc.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorIff
import Definitions.hex_d4.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSplittingUnitFaithfullyFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits TensorProduct
open GlobalTheory

theorem GlobalTheory.unit_splits_of_projective_faithfullyFlat :
    ∀ (R D : Type) [CommRing R] [CommRing D] [Algebra R D], Module.Finite R D →
    Module.Projective R D → Module.FaithfullyFlat R D → ∃ τ : D →ₗ[R] R, τ 1 = 1 := by sorry
