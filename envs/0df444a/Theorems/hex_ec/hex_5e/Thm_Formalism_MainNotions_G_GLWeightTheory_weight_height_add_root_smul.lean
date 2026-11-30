-- Prove2me | Theorems.hex_ec.hex_5e.Thm_Formalism_MainNotions_G_GLWeightTheory_weight_height_add_root_smul
-- name    : Formalism.MainNotions.G.GLWeightTheory.weight_height_add_root_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:40:25.512419+00:00
-- url     : https://prove2.me/theorems/ec5ea90a-2039-44c5-a41a-1a316d6d9cf9
-- title:
--   GLWeight Theory: weight height add root smul
-- statement:
--   The GLWeight Theory construction uses the weight height add root smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringSpanLowerDividedPowerMem.lean#L21-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/LoweringSpanLowerDividedPowerMem.lean#L21-L28

import Definitions.hex_9f.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_RaiseLowerPowCommutatorOnWeight
import Definitions.hex_29.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_LoweringSpanLowerDividedPowerMem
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
variable {n : ℕ} {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {V : Type*} [AddCommGroup V] [Module (KK O) V] [Module O V] [IsScalarTower O (KK O) V]

theorem Formalism.MainNotions.G.GLWeightTheory.weight_height_add_root_smul (nu : Fin n → ℤ) (a b : Fin n) (l : ℕ) :
    weightHeightAscending (nu + (l : ℤ) • rootW a b) = weightHeightAscending nu + l * (((a : ℕ) : ℤ) - ((b : ℕ) : ℤ)) := by sorry
