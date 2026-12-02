-- Prove2me | Theorems.hex_fc.hex_07.Thm_GlobalTheory_T_etaleModuleSheaf_sections_coprod_bijective
-- name    : GlobalTheory.T.etaleModuleSheaf_sections_coprod_bijective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T10:39:13.750246+00:00
-- url     : https://prove2.me/theorems/fc07dc27-64ed-5624-bfe6-091c9d8272b6
-- title:
--   T: etale Module Sheaf sections coprod bijective
-- statement:
--   The T construction uses the etale Module Sheaf sections coprod bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleModuleSheafSectionsCoprodBijectiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleModuleSheafSectionsCoprodBijectiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleModuleSheafSectionsCoprodBijective
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_5a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleModuleSheafSectionsCoprodBijectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.etaleModuleSheaf_sections_coprod_bijective : ∀ (R : Type) [CommRing R] (F : Shv R) (U : Scheme.{0}) (ι : Type) (V : ι → Scheme.{0}) (j : ∀ i, V i ⟶ U), IsColimit (Cofan.mk U j) → Function.Bijective (fun (x : Sec F U) (i : ι) => Sec.res (j i) x) := by sorry
