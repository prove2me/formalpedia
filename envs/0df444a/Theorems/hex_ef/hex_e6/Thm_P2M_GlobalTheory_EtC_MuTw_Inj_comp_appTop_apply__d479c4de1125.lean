-- Prove2me | Theorems.hex_ef.hex_e6.Thm_P2M_GlobalTheory_EtC_MuTw_Inj_comp_appTop_apply__d479c4de1125
-- name    : P2M_GlobalTheory_EtC_MuTw_Inj_comp_appTop_apply__d479c4de1125
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T14:06:22.203689+00:00
-- url     : https://prove2.me/theorems/efe633fb-c5f9-55a3-b8b8-8a042368abaf
-- title:
--   P2 M Global Theory Et C Mu Tw Inj comp app Top apply  d479c4de1125: P2 M Global Theory Et C Mu Tw Inj comp app Top apply  d479c4de1125
-- statement:
--   The P2 M Global Theory Et C Mu Tw Inj comp app Top apply  d479c4de1125 construction uses the P2 M Global Theory Et C Mu Tw Inj comp app Top apply  d479c4de1125 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistOneToRootsOfUnitySectionsInjective.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistOneToRootsOfUnitySectionsInjective.lean#L16-L18

import Mathlib
import Definitions.hex_54.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuValInjective
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_aa.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocallyIffAffineEtalePointCoverStatement
import Definitions.hex_64.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafOfRingFunctorSectionsLocallyBijectiveStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_9b.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootPowUnitSubProdPropertiesStatement
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_f5.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneToRootsOfUnitySectionsInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.EtC.MuTw
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MuTw GlobalTheory.EtC.MuTw.Inj
variable (q : ℕ) [NeZero q]

theorem P2M_GlobalTheory_EtC_MuTw_Inj_comp_appTop_apply__d479c4de1125 {X Y Z : Scheme.{0}} (g : X ⟶ Y) (h : Y ⟶ Z) (a : Γ(Z, ⊤)) :
    (g ≫ h).appTop.hom a = g.appTop.hom (h.appTop.hom a) := by sorry

alias «GlobalTheory».«EtC».«MuTw».«Inj».«comp_appTop_apply'» := P2M_GlobalTheory_EtC_MuTw_Inj_comp_appTop_apply__d479c4de1125
