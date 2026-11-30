-- Prove2me | Theorems.hex_e6.hex_eb.Thm_GlobalTheory_modDepthGE_two_quotient_pow_of_free_of_isRegularLocalRing
-- name    : GlobalTheory.modDepthGE_two_quotient_pow_of_free_of_isRegularLocalRing
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:33:54.506474+00:00
-- url     : https://prove2.me/theorems/e6eb48ba-63be-591b-8960-8a238e908c91
-- title:
--   Global Theory: mod Depth GE two quotient pow of free of is Regular Local Ring
-- statement:
--   The Global Theory construction uses the mod Depth GE two quotient pow of free of is Regular Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoQuotientPowFreeOverRegularLocalRing.lean#L13-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoQuotientPowFreeOverRegularLocalRing.lean#L13-L42

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_a0.hex_46.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ExistsIsRegularAppendOfModDepthGE
import Definitions.hex_5f.hex_be.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_Bridge
import Definitions.hex_bb.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsRegularOfSupportDimQuotientAddLengthLe
import Definitions.hex_d0.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGEThreeOfFreeRegularLocal
import Definitions.hex_58.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoQuotientPowFreeOverRegularLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open Pointwise

theorem GlobalTheory.modDepthGE_two_quotient_pow_of_free_of_isRegularLocalRing :
    ∀ (R : Type) [CommRing R] [IsRegularLocalRing R], 3 ≤ ringKrullDim R → ∀ f ∈ maximalIdeal R,
      f ≠ 0 → ∀ (B : Type) [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Free R B]
      [Nontrivial B] (k : ℕ), 1 ≤ k →
      ReciprocityTheory.CA.ModDepthGE R (B ⧸ (Ideal.span {f}).map (algebraMap R B) ^ k) 2 := by sorry
