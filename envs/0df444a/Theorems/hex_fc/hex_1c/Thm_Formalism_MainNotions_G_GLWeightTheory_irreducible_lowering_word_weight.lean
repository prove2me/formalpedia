-- Prove2me | Theorems.hex_fc.hex_1c.Thm_Formalism_MainNotions_G_GLWeightTheory_irreducible_lowering_word_weight
-- name    : Formalism.MainNotions.G.GLWeightTheory.irreducible_lowering_word_weight
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T12:34:04.070154+00:00
-- url     : https://prove2.me/theorems/fc1c8dcb-0363-5755-bd1e-870d9a8d7b05
-- title:
--   GLWeight Theory: irreducible lowering word weight
-- statement:
--   The GLWeight Theory construction uses the irreducible lowering word weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestCoordinateFunctional.lean#L25-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/ExistsHighestCoordinateFunctional.lean#L25-L58

import Definitions.hex_69.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IrreducibleStableContainsEqTop
import Definitions.hex_a8.hex_94.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExistsHighestCoordinateFunctional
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

theorem Formalism.MainNotions.G.GLWeightTheory.irreducible_lowering_word_weight [NeZero n] {E : GLOps n (KK O) V} {lam : Fin n → ℤ} {v : V} (hI : IsIrrHW E lam v)
    {u : Module.End (KK O) V} (hu : u ∈ loweringOperatorMonoid E) :
    ∃ nu, u v ∈ weightSp E nu ∧ ((nu = lam ∧ u v = v) ∨ weightHeightAscending lam < weightHeightAscending nu) ∧
      nu 0 ≤ lam 0 ∧ lam (lastIdx n) ≤ nu (lastIdx n) := by sorry
