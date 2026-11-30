-- Prove2me | Theorems.hex_f5.hex_1a.Thm_Formalism_MainNotions_G_GLWeightTheory_equivariant_lifts_monoid
-- name    : Formalism.MainNotions.G.GLWeightTheory.equivariant_lifts_monoid
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:20:17.312868+00:00
-- url     : https://prove2.me/theorems/f51a3ab0-193d-583b-805e-89b3458b6b9c
-- title:
--   GLWeight Theory: equivariant lifts monoid
-- statement:
--   The GLWeight Theory construction uses the equivariant lifts monoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantInjectiveOfCyclic.lean#L54-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/EquivariantInjectiveOfCyclic.lean#L54-L66

import Definitions.hex_25.hex_0d.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantKillsCyclicOfZero
import Definitions.hex_d8.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_EquivariantInjectiveOfCyclic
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
variable {n : ℕ} {K V V' : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

theorem Formalism.MainNotions.G.GLWeightTheory.equivariant_lifts_monoid (E : GLOps n K V) (E' : GLOps n K V') (T : V →ₗ[K] V') (hT : IsEquivariantMap E E' T)
    {u' : Module.End K V'} (hu : u' ∈ Umon E') : ∃ u ∈ Umon E, ∀ y, T (u y) = u' (T y) := by sorry
