-- Prove2me | Theorems.hex_de.hex_56.Thm_GlobalTheory_T_moduleInjective_hom_free_etaleSheaf_injective
-- name    : GlobalTheory.T.moduleInjective_hom_free_etaleSheaf_injective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:23:34.678262+00:00
-- url     : https://prove2.me/theorems/de56d323-02c7-5ac2-bfae-5ce716909796
-- title:
--   T: module Injective hom free etale Sheaf injective
-- statement:
--   The T construction uses the module Injective hom free etale Sheaf injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleInjectiveHomFreeEtaleSheafInjectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModuleInjectiveHomFreeEtaleSheafInjectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_38.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleInjectiveHomFreeEtaleSheafInjective
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_47.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleInjectiveHomFreeEtaleSheafInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.moduleInjective_hom_free_etaleSheaf_injective : ∀ (R : Type) [CommRing R] (J : Shv R) [Injective J] (P : PSh), Module.Injective (ULift.{1} R) ((free R).obj P ⟶ J) := by sorry
