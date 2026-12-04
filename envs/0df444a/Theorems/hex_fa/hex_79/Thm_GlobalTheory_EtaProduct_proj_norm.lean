-- Prove2me | Theorems.hex_fa.hex_79.Thm_GlobalTheory_EtaProduct_proj_norm
-- name    : GlobalTheory.EtaProduct.proj_norm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:06:19.72363+00:00
-- url     : https://prove2.me/theorems/fa79d6df-e7be-5191-b85f-b5a88711ebc2
-- title:
--   Eta Product: proj norm
-- statement:
--   The Eta Product construction uses the proj norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaTildeHeckeCharSplitMulSignOfNormFormula.lean#L154-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaTildeHeckeCharSplitMulSignOfNormFormula.lean#L154-L161

import Mathlib
import Definitions.hex_39.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHalfIdem
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_0a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedHeckeCharHalfExponentRestrictQua
import Definitions.hex_ff.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleAt
import Definitions.hex_3e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHeckeCharacterOfUnitaryTensorIdeles
import Definitions.hex_c0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaTildeHeckeCharSplitMulSignOfNormFormula
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Pointwise
open GlobalTheory GlobalTheory.EtaProduct

theorem GlobalTheory.EtaProduct.proj_norm {A : Type} [CommRing A] (c : A →+* A) {e : A} (he : e * e = e) (hc : c e = e) (y : Aˣ) :
    GlobalTheory.InertTrivial.proj e he (y * Units.map c.toMonoidHom y) =
      GlobalTheory.InertTrivial.proj e he y * Units.map c.toMonoidHom (GlobalTheory.InertTrivial.proj e he y) := by sorry
