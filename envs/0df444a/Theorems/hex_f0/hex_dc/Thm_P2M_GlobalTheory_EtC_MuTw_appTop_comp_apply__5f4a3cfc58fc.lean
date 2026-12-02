-- Prove2me | Theorems.hex_f0.hex_dc.Thm_P2M_GlobalTheory_EtC_MuTw_appTop_comp_apply__5f4a3cfc58fc
-- name    : P2M_GlobalTheory_EtC_MuTw_appTop_comp_apply__5f4a3cfc58fc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T14:10:47.506387+00:00
-- url     : https://prove2.me/theorems/f0dc68a8-91ca-5a62-9998-4629ad7c8dff
-- title:
--   P2 M Global Theory Et C Mu Tw app Top comp apply  5f4a3cfc58fc: P2 M Global Theory Et C Mu Tw app Top comp apply  5f4a3cfc58fc
-- statement:
--   The P2 M Global Theory Et C Mu Tw app Top comp apply  5f4a3cfc58fc construction uses the P2 M Global Theory Et C Mu Tw app Top comp apply  5f4a3cfc58fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistOneToRootsOfUnitySectionsSurjective.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TateTwistOneToRootsOfUnitySectionsSurjective.lean#L12-L14

import Mathlib
import Definitions.hex_54.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuValInjective
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ed.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPrimitiveRootAndRootsOfUnityStatement
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRulesStatement
import Definitions.hex_7e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneToRootsOfUnitySectionsInjectiveStatement
import Definitions.hex_97.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistOneToRootsOfUnitySectionsSurjective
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.MuTw

theorem P2M_GlobalTheory_EtC_MuTw_appTop_comp_apply__5f4a3cfc58fc {W V U : Scheme.{0}} (k : W ⟶ V) (g : V ⟶ U) (a : Γ(U, ⊤)) :
    (k ≫ g).appTop.hom a = k.appTop.hom (g.appTop.hom a) := by sorry

alias «GlobalTheory».«EtC».«MuTw».«appTop_comp_apply'» := P2M_GlobalTheory_EtC_MuTw_appTop_comp_apply__5f4a3cfc58fc
