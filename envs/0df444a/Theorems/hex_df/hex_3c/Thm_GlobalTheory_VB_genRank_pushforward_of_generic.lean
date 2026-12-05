-- Prove2me | Theorems.hex_df.hex_3c.Thm_GlobalTheory_VB_genRank_pushforward_of_generic
-- name    : GlobalTheory.VB.genRank_pushforward_of_generic
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:10:43.791429+00:00
-- url     : https://prove2.me/theorems/df3c5dc6-c4f8-5861-ac6c-27e1e09678f2
-- title:
--   VB: gen Rank pushforward of generic
-- statement:
--   The VB construction uses the gen Rank pushforward of generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericRankPushforward.lean#L8-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericRankPushforward.lean#L8-L85

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_22.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRankPushforward
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open GlobalTheory.VB
open GlobalTheory GlobalTheory.VB

theorem GlobalTheory.VB.genRank_pushforward_of_generic : ∀ (T T' : Scheme.{0}) [IsIntegral T] [IsIntegral T']
    (ρ : T' ⟶ T) (h : ρ (genericPoint T') ⤳ genericPoint T),
    (∀ V : T'.Opens, genericPoint T' ∈ V → ∃ U : T.Opens, genericPoint T ∈ U ∧ ρ ⁻¹ᵁ U ≤ V) →
    ∀ F : T'.Modules, genRank ((Scheme.Modules.pushforward ρ).obj F) =
      (letI := (T.presheaf.stalkSpecializes h ≫ ρ.stalkMap (genericPoint T')).hom.toAlgebra;
        Module.finrank T.functionField T'.functionField) * genRank F := by sorry
