-- Prove2me | Theorems.hex_df.hex_d0.Thm_GlobalTheory_BlockReps_proj_fin
-- name    : GlobalTheory.BlockReps.proj_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:18:45.586742+00:00
-- url     : https://prove2.me/theorems/dfd0fb30-90e2-5506-8555-46b46365ac8d
-- title:
--   Block Reps: proj fin
-- statement:
--   The Block Reps construction uses the proj fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L14-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GlBlockFiniteDimModuleStructure.lean#L14-L43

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

theorem GlobalTheory.BlockReps.proj_fin {W : Submodule ℂ V} (hW : KStable act W) {ν : Ix p q → ℚ} (F : Finset (Ix p q → ℚ))
    (hF : ν ∉ F) :
    ∀ y ∈ wtSub act ν, ∀ z ∈ ⨆ μ ∈ F, wtSub act μ, y + z ∈ W → y ∈ W := by sorry
