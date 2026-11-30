-- Prove2me | Theorems.hex_e2.hex_95.Thm_Formalism_MainNotions_G_GLWeightTheory_lowering_word_weight_or_nMinus
-- name    : Formalism.MainNotions.G.GLWeightTheory.lowering_word_weight_or_nMinus
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T12:31:23.458293+00:00
-- url     : https://prove2.me/theorems/e2957f5b-297b-51a3-ac65-206f8ae66526
-- title:
--   GLWeight Theory: lowering word weight or n Minus
-- statement:
--   The GLWeight Theory construction uses the lowering word weight or n Minus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringWordWeightOrNMinus.lean#L214-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringWordWeightOrNMinus.lean#L214-L238

import Definitions.hex_43.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_NontrivialIsotypicWeightZeroKilled
import Definitions.hex_6b.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringWordWeightOrNMinus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
attribute [local instance 100] LieRing.ofAssociativeRing
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.lowering_word_weight_or_nMinus {E : GLOps n K V} (hs : OperatorsShiftWeightsByRoots E) {mu : Fin n → ℤ} {v : V}
    (hv : v ∈ weightSp E mu) {u : Module.End K V} (hu : u ∈ loweringWordMonoid E) :
    (∃ ν, u v ∈ weightSp E ν) ∧ (u v = v ∨ u v ∈ nMinus E) := by sorry
