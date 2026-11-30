-- Prove2me | Theorems.hex_e0.hex_27.Thm_GlobalTheory_fg_of_saturated_ideal_power_into_image
-- name    : GlobalTheory.fg_of_saturated_ideal_power_into_image
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:26:31.138314+00:00
-- url     : https://prove2.me/theorems/e027bc61-4267-484a-946f-6fb64e9e3d35
-- title:
--   Global Theory: fg of saturated ideal power into image
-- statement:
--   The Global Theory construction uses the fg of saturated ideal power into image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FgOfSaturatedIdealPowerIntoImage.lean#L7-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FgOfSaturatedIdealPowerIntoImage.lean#L7-L73

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_06.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FgOfSaturatedIdealPowerIntoImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
open GlobalTheory

theorem GlobalTheory.fg_of_saturated_ideal_power_into_image :
    ∀ (S : Type) [CommRing S] [IsDomain S] [IsNoetherianRing S] (I : Ideal S),
      (∀ (k : ℕ) (c : FractionRing S), (∀ a ∈ I ^ k, IsLocalization.IsInteger S (a • c)) →
        IsLocalization.IsInteger S c) →
      ∀ (M : Type) [AddCommGroup M] [Module S M] [Module.Finite S M]
        (N : Submodule S (FractionRing S ⊗[S] M)),
        (∀ z ∈ N, ∃ k : ℕ, ∀ a ∈ I ^ k,
          a • z ∈ LinearMap.range (TensorProduct.mk S (FractionRing S) M 1)) → N.FG := by sorry
