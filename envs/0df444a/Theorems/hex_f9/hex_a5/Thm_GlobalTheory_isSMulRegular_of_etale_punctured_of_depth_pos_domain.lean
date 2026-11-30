-- Prove2me | Theorems.hex_f9.hex_a5.Thm_GlobalTheory_isSMulRegular_of_etale_punctured_of_depth_pos_domain
-- name    : GlobalTheory.isSMulRegular_of_etale_punctured_of_depth_pos_domain
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:28:54.701808+00:00
-- url     : https://prove2.me/theorems/f9a518f7-87ea-5dfb-a816-d301e4b7a7fc
-- title:
--   Global Theory: is SMul Regular of etale punctured of depth pos domain
-- statement:
--   The Global Theory construction uses the is SMul Regular of etale punctured of depth pos domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularOfEtalePuncturedOfDepthPosDomain.lean#L8-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularOfEtalePuncturedOfDepthPosDomain.lean#L8-L51

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_a0.hex_46.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ExistsIsRegularAppendOfModDepthGE
import Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfEtalePuncturedOfDepthPosDomain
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

theorem GlobalTheory.isSMulRegular_of_etale_punctured_of_depth_pos_domain :
    ∀ (S : Type) [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S] (A : Type)
      [CommRing A] [Algebra S A], ReciprocityTheory.CA.ModDepthGE S A 1 →
      (∀ (p : Ideal S) [p.IsPrime], p ≠ maximalIdeal S →
        Algebra.Etale (Localization.AtPrime p) (TensorProduct S (Localization.AtPrime p) A)) →
      ∀ s : S, s ≠ 0 → IsSMulRegular A s := by sorry
