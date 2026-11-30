-- Prove2me | Theorems.hex_f7.hex_bf.Thm_GlobalTheory_TwFree_twist_free
-- name    : GlobalTheory.TwFree.twist_free
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:11:13.926699+00:00
-- url     : https://prove2.me/theorems/f7bf117f-6a6c-5eea-afcb-6ffe59c02dd7
-- title:
--   Tw Free: twist free
-- statement:
--   The Tw Free construction uses the twist free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistModuleFreeAndGeneratorSummand.lean#L112-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistModuleFreeAndGeneratorSummand.lean#L112-L123

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_9b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdPropertiesStatement
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistModuleFreeAndGeneratorSummand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.TwFree
variable (q : ℕ) [NeZero q] (A : Type) [CommRing A]
variable [Nontrivial A]
variable (i : ℤ)

theorem GlobalTheory.TwFree.twist_free : ∀ (q : ℕ) [NeZero q] (i : ℤ) (A : Type) [CommRing A] [Nontrivial A],
    Module.Free (ULift.{1} (ZMod q)) ((Prim q A →₀ ULift.{1} (ZMod q)) ⧸ twRel q i A) ∧
    ∀ ζ : Prim q A, ∃ f : ((Prim q A →₀ ULift.{1} (ZMod q)) ⧸ twRel q i A) →ₗ[ULift.{1} (ZMod q)] ULift.{1} (ZMod q),
      f (Submodule.Quotient.mk (Finsupp.single ζ 1)) = 1 := by sorry
