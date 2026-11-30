-- Prove2me | Theorems.hex_df.hex_35.Thm_GlobalTheory_injective_and_saturated_of_injective_mod_regular
-- name    : GlobalTheory.injective_and_saturated_of_injective_mod_regular
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:15.269717+00:00
-- url     : https://prove2.me/theorems/df35eada-9c7e-407d-98ea-b8aa1eb2097a
-- title:
--   Global Theory: injective and saturated of injective mod regular
-- statement:
--   The Global Theory construction uses the injective and saturated of injective mod regular property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveAndSaturatedOfInjectiveModRegular.lean#L7-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveAndSaturatedOfInjectiveModRegular.lean#L7-L57

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_f4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveAndSaturatedOfInjectiveModRegular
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

theorem GlobalTheory.injective_and_saturated_of_injective_mod_regular :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (A B : Type) [CommRing A]
      [Algebra R A] [Module.Finite R A] [CommRing B] [Algebra R B] (f : R),
      f ∈ maximalIdeal R → IsSMulRegular B f → ∀ ψ : A →ₐ[R] B,
      (∀ a : A, ψ a ∈ (Ideal.span {f}).map (algebraMap R B) →
        a ∈ (Ideal.span {f}).map (algebraMap R A)) →
      Function.Injective ψ ∧ ∀ b : B, f • b ∈ ψ.range → b ∈ ψ.range := by sorry
