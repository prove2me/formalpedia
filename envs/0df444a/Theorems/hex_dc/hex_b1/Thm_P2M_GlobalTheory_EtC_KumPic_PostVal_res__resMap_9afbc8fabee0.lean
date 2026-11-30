-- Prove2me | Theorems.hex_dc.hex_b1.Thm_P2M_GlobalTheory_EtC_KumPic_PostVal_res__resMap_9afbc8fabee0
-- name    : P2M_GlobalTheory_EtC_KumPic_PostVal_res__resMap_9afbc8fabee0
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:13:21.527318+00:00
-- url     : https://prove2.me/theorems/dcb153b7-45fd-5f48-b5c1-e988483ca50b
-- title:
--   P2 M Global Theory Et C Kum Pic Post Val res  res Map 9afbc8fabee0: P2 M Global Theory Et C Kum Pic Post Val res  res Map 9afbc8fabee0
-- statement:
--   The P2 M Global Theory Et C Kum Pic Post Val res  res Map 9afbc8fabee0 construction uses the P2 M Global Theory Et C Kum Pic Post Val res  res Map 9afbc8fabee0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerLiftedCocycleImageEqPicardClass.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerLiftedCocycleImageEqPicardClass.lean#L23-L27

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_51.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwZ
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_38.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneralLinearGroupDetMapFinOne
import Definitions.hex_1f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerLiftedCocycleImageEqPicardClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.KumPic
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.KumPic GlobalTheory.EtC.KumPic.PostVal

theorem P2M_GlobalTheory_EtC_KumPic_PostVal_res__resMap_9afbc8fabee0 {C G : Shv ℤ} (φ : C ⟶ G) : resι ℤ C ≫ (resMap ℤ φ).f 0 = φ ≫ resι ℤ G := by sorry

alias «GlobalTheory».«EtC».«KumPic».«PostVal».«resι_resMap» := P2M_GlobalTheory_EtC_KumPic_PostVal_res__resMap_9afbc8fabee0
