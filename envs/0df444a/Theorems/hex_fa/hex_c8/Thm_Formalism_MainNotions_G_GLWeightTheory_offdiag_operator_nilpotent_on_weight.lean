-- Prove2me | Theorems.hex_fa.hex_c8.Thm_Formalism_MainNotions_G_GLWeightTheory_offdiag_operator_nilpotent_on_weight
-- name    : Formalism.MainNotions.G.GLWeightTheory.offdiag_operator_nilpotent_on_weight
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:38:11.307922+00:00
-- url     : https://prove2.me/theorems/fac81c23-92fc-5058-b537-11601dc71119
-- title:
--   GLWeight Theory: offdiag operator nilpotent on weight
-- statement:
--   The GLWeight Theory construction uses the offdiag operator nilpotent on weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntriesBetweenExtremeHighest.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntriesBetweenExtremeHighest.lean#L33-L48

import Definitions.hex_af.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_TraceProjectionIsInvProj
import Definitions.hex_41.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightEntriesBetweenExtremeHighest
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

theorem Formalism.MainNotions.G.GLWeightTheory.offdiag_operator_nilpotent_on_weight [CharZero (KK O)] [FiniteDimensional (KK O) V] {E : GLOps n (KK O) V} (hE : IsGLRep E)
    {nu : Fin n → ℤ} {x : V} (hx : x ∈ weightSp E nu) {a c : Fin n} (hac : a ≠ c) :
    ∃ j : ℕ, ((E a c) ^ j) x = 0 := by sorry
