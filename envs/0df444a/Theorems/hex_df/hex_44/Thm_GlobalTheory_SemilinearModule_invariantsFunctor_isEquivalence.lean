-- Prove2me | Theorems.hex_df.hex_44.Thm_GlobalTheory_SemilinearModule_invariantsFunctor_isEquivalence
-- name    : GlobalTheory.SemilinearModule.invariantsFunctor_isEquivalence
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T19:53:03.158552+00:00
-- url     : https://prove2.me/theorems/df4461ef-4830-427b-a748-cde2855e9b59
-- title:
--   Semilinear Module: invariants Functor is Equivalence
-- statement:
--   The Semilinear Module construction uses the invariants Functor is Equivalence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/IsFreeRingActionIffInertiaEqBotOfIsPrime.lean#L737-L741
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/IsFreeRingActionIffInertiaEqBotOfIsPrime.lean#L737-L741

import Mathlib
import Definitions.hex_0d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUnitSmulEqOfBijectiveToSpanSingleton
import Definitions.hex_c3.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsFreeRingActionIffInertiaEqBotOfIsPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory
universe w v u
open CategoryTheory
open GlobalTheory.SemilinearModule
attribute [instance] addCommGroup module action semilinear
variable (G : Type v) [Group G] (A : Type u) [CommRing A] [MulSemiringAction G A]
variable {G A}

theorem GlobalTheory.SemilinearModule.invariantsFunctor_isEquivalence [Finite G] (h : IsFreeRingAction G A) :
    (invariantsFunctor.{max w u} G A).IsEquivalence := by sorry
