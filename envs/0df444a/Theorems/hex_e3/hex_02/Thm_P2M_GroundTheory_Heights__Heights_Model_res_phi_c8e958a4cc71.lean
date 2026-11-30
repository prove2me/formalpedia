-- Prove2me | Theorems.hex_e3.hex_02.Thm_P2M_GroundTheory_Heights__Heights_Model_res_phi_c8e958a4cc71
-- name    : P2M_GroundTheory_Heights__Heights_Model_res_phi_c8e958a4cc71
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:35:10.499271+00:00
-- url     : https://prove2.me/theorems/e302796f-5cf0-517d-be3d-da86d1bda200
-- title:
--   P2 M Ground Theory Heights  Heights Model res phi c8e958a4cc71: P2 M Ground Theory Heights  Heights Model res phi c8e958a4cc71
-- statement:
--   The P2 M Ground Theory Heights  Heights Model res phi c8e958a4cc71 construction uses the P2 M Ground Theory Heights  Heights Model res phi c8e958a4cc71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadGlue.lean#L81-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PSpreadGlue.lean#L81-L104

import Mathlib
import Definitions.hex_e0.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsSpreadGlue
import Definitions.hex_25.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_StatementsIsoGlueTwo
import Definitions.hex_04.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PVectorBundleLocal
import Definitions.hex_80.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadBundle
import Definitions.hex_b9.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_GlueCoherence
import Definitions.hex_bf.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PSpreadGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Model
open CategoryTheory AlgebraicGeometry
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_Model_res_phi_c8e958a4cc71 {T' T P O O₁ O' Y : Scheme.{0}} {u : T' ⟶ T} {a : T ⟶ P} {c : T' ⟶ P} (E1 : u ≫ a = c)
    {gO : P ⟶ O} {gO₁ : T ⟶ O₁} {j : O₁ ⟶ O} (sq1 : gO₁ ≫ j = a ≫ gO)
    {ιP : P ⟶ Y} {ι₁ : T ⟶ Y} (hι : a ≫ ιP = ι₁)
    {gO' : T' ⟶ O'} {k : O' ⟶ O₁} (eg : u ≫ gO₁ = gO' ≫ k) {ι' : T' ⟶ Y} (eι : u ≫ ι₁ = ι')
    (e'ι : c ≫ ιP = ι') (e' : (gO' ≫ k) ≫ j = c ≫ gO)
    {F : O.Modules} {F₁ : O₁.Modules} {E : Y.Modules} (e : (Scheme.Modules.pullback j).obj F ≅ F₁)
    (Rs : (Scheme.Modules.pullback gO₁).obj F₁ ≅ (Scheme.Modules.pullback ι₁).obj E) :
    pullbackIsoAlong E1 ((pullbackCompIso (rfl : a ≫ gO = a ≫ gO) (Iso.refl _)).symm ≪≫
        pullbackCompIso sq1 e ≪≫ Rs ≪≫ pullbackCompIso hι (Iso.refl _)) =
      (pullbackCompIso (rfl : c ≫ gO = c ≫ gO) (Iso.refl _)).symm ≪≫ pullbackCompIso e' e ≪≫
        (pullbackCompIso eg (Iso.refl _) ≪≫ (Scheme.Modules.pullback u).mapIso Rs ≪≫
          (pullbackCompIso eι (Iso.refl _)).symm) ≪≫
        pullbackCompIso e'ι (Iso.refl _) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«res_phi» := P2M_GroundTheory_Heights__Heights_Model_res_phi_c8e958a4cc71
