-- Prove2me | Theorems.hex_f3.hex_fa.Thm_P2M_GlobalTheory_EtC_sec_res_id__ff4233ef81f2
-- name    : P2M_GlobalTheory_EtC_sec_res_id__ff4233ef81f2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:37:33.536325+00:00
-- url     : https://prove2.me/theorems/f3fabae4-73c7-5b05-b5a3-af36f96e8320
-- title:
--   P2 M Global Theory Et C sec res id  ff4233ef81f2: P2 M Global Theory Et C sec res id  ff4233ef81f2
-- statement:
--   The P2 M Global Theory Et C sec res id  ff4233ef81f2 construction uses the P2 M Global Theory Et C sec res id  ff4233ef81f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleModuleSheafSectionsCoprodBijective.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleModuleSheafSectionsCoprodBijective.lean#L12-L14

import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecSigmaBijectiveStatement
import Definitions.hex_0b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleModuleSheafSectionsCoprodBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem P2M_GlobalTheory_EtC_sec_res_id__ff4233ef81f2 {R : Type} [CommRing R] {F : Shv R} {U : Scheme.{0}} (x : Sec F U) :
    Sec.res (𝟙 U) x = x := by sorry

alias «GlobalTheory».«EtC».«sec_res_id'» := P2M_GlobalTheory_EtC_sec_res_id__ff4233ef81f2
