-- Prove2me | Theorems.hex_e8.hex_18.Thm_PositivityTheory_UnitarySelfGeneration_anti_avoid
-- name    : PositivityTheory.UnitarySelfGeneration.anti_avoid
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T23:42:45.64819+00:00
-- url     : https://prove2.me/theorems/e8187ac5-b02c-5b98-90d5-e29581c3acc0
-- title:
--   Unitary Self Generation: anti avoid
-- statement:
--   The Unitary Self Generation construction uses the anti avoid property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGTheta.lean#L32-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/TwGTheta.lean#L32-L127

import Mathlib
import Definitions.hex_f4.hex_8c.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGDiff
import Definitions.hex_a9.hex_11.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwGTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration

theorem PositivityTheory.UnitarySelfGeneration.anti_avoid {B : Type} [CommRing B] (σ : B ≃+* B) (hσ : ∀ x, σ (σ x) = x) (I : Ideal B)
    (hI : ∀ x ∈ I, σ x ∈ I) (hspan : Ideal.span (Set.range fun x : B => x - σ x) = ⊤)
    (S : Finset (Ideal B)) (hS : ∀ P ∈ S, P.IsMaximal ∧ ¬ I ≤ P * I) :
    ∃ x ∈ I, ∀ P ∈ S, x - σ x ∉ P * I := by sorry
