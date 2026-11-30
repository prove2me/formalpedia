-- Prove2me | Theorems.hex_f6.hex_9f.Thm_UpperTheory_V_AlgebraTools_cotInd_extend
-- name    : UpperTheory.V.AlgebraTools.cotInd_extend
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:10:32.909126+00:00
-- url     : https://prove2.me/theorems/f69f3753-a243-48f5-8f7f-399fb22ffac4
-- title:
--   Algebra Tools: cot Ind extend
-- statement:
--   The Algebra Tools construction uses the cot Ind extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCotExtend.lean#L6-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/CaCotExtend.lean#L6-L41

import Mathlib
import Definitions.hex_39.hex_93.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CotInd
import Definitions.hex_8e.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_CaCotExtend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.AlgebraTools

theorem UpperTheory.V.AlgebraTools.cotInd_extend :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (κ : Type) [Fintype κ] (x : κ → R), CotInd R x →
      ∃ (s : ℕ) (y : Fin s → R), CotInd R (Sum.elim x y) ∧
        Ideal.span (Set.range (Sum.elim x y)) = maximalIdeal R ∧
        Fintype.card κ + s = (maximalIdeal R).spanFinrank := by sorry
