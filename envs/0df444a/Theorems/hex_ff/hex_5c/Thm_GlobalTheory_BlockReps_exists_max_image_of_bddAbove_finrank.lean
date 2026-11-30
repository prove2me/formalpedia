-- Prove2me | Theorems.hex_ff.hex_5c.Thm_GlobalTheory_BlockReps_exists_max_image_of_bddAbove_finrank
-- name    : GlobalTheory.BlockReps.exists_max_image_of_bddAbove_finrank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:31:45.79801+00:00
-- url     : https://prove2.me/theorems/ff5cc1e3-b1d7-543d-99cf-55fbf7672920
-- title:
--   Block Reps: exists max image of bdd Above finrank
-- statement:
--   The Block Reps construction uses the exists max image of bdd Above finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L559-L570
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L559-L570

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.TensorHW
noncomputable section
open GlobalTheory GlobalTheory.BlockReps
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V}

theorem GlobalTheory.BlockReps.exists_max_image_of_bddAbove_finrank (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (P : Submodule ℂ V → Prop) (h : P ⊥) :
    ∃ U, (U ≤ W ∧ P U) ∧ ∀ U', U' ≤ W → U ≤ U' → P U' → U' ≤ U := by sorry
