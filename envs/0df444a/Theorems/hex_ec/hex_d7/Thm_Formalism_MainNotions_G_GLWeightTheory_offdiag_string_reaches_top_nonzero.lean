-- Prove2me | Theorems.hex_ec.hex_d7.Thm_Formalism_MainNotions_G_GLWeightTheory_offdiag_string_reaches_top_nonzero
-- name    : Formalism.MainNotions.G.GLWeightTheory.offdiag_string_reaches_top_nonzero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:31:15.830324+00:00
-- url     : https://prove2.me/theorems/ecd73606-9e5b-52b6-a81b-cc39ce834196
-- title:
--   GLWeight Theory: offdiag string reaches top nonzero
-- statement:
--   The GLWeight Theory construction uses the offdiag string reaches top nonzero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntriesBetweenExtremeHighest.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/WeightEntriesBetweenExtremeHighest.lean#L50-L57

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

theorem Formalism.MainNotions.G.GLWeightTheory.offdiag_string_reaches_top_nonzero [CharZero (KK O)] [FiniteDimensional (KK O) V] {E : GLOps n (KK O) V} (hE : IsGLRep E)
    {nu : Fin n → ℤ} {x : V} (hx : x ∈ weightSp E nu) (h0 : x ≠ 0) {a c : Fin n} (hac : a ≠ c) :
    ∃ j : ℕ, ((E a c) ^ j) x ≠ 0 ∧ E a c (((E a c) ^ j) x) = 0 := by sorry
