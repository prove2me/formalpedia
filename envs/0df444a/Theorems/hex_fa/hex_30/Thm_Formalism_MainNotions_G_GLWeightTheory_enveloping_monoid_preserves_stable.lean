-- Prove2me | Theorems.hex_fa.hex_30.Thm_Formalism_MainNotions_G_GLWeightTheory_enveloping_monoid_preserves_stable
-- name    : Formalism.MainNotions.G.GLWeightTheory.enveloping_monoid_preserves_stable
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:35:07.125956+00:00
-- url     : https://prove2.me/theorems/fa30cef1-9198-5e7e-8eb5-1cb79a00d215
-- title:
--   GLWeight Theory: enveloping monoid preserves stable
-- statement:
--   The GLWeight Theory construction uses the enveloping monoid preserves stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EnvelopingMonoidPreservesStable.lean#L101-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EnvelopingMonoidPreservesStable.lean#L101-L120

import Definitions.hex_b3.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_IsotypicProjectorFixedMem
import Definitions.hex_18.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EnvelopingMonoidPreservesStable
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
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem Formalism.MainNotions.G.GLWeightTheory.enveloping_monoid_preserves_stable (E : GLOps n K V) (W : Submodule K V) (hW : ∀ a b, ∀ z ∈ W, E a b z ∈ W)
    (u : Module.End K V) (hu : u ∈ Umon E) : ∀ z ∈ W, u z ∈ W := by sorry
