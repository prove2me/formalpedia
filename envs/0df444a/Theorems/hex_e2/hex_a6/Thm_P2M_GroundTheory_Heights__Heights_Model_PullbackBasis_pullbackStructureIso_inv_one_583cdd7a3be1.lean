-- Prove2me | Theorems.hex_e2.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_pullbackStructureIso_inv_one_583cdd7a3be1
-- name    : P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_pullbackStructureIso_inv_one_583cdd7a3be1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T10:14:01.157345+00:00
-- url     : https://prove2.me/theorems/e2a63b07-8d72-5c75-b83e-dd8c3350cd86
-- title:
--   P2 M Ground Theory Heights  Heights Model Pullback Basis pullback Structure Iso inv one 583cdd7a3be1: P2 M Ground Theory Heights  Heights Model Pullback Basis pullback Structure Iso inv one 583cdd7a3b
-- statement:
--   The P2 M Ground Theory Heights  Heights Model Pullback Basis pullback Structure Iso inv one 583cdd7a3be1 construction uses the P2 M Ground Theory Heights  Heights Model Pullback Basis pullback Structure Iso inv one 583cdd7a3be1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L127-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/IntegralModels/PPullbackBasis.lean#L127-L135

import Mathlib
import Definitions.hex_6e.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PullbackBasis
import Definitions.hex_91.hex_a5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_ImmersionPullback
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_00.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PPullbackBasis
import Theorems.hex_06.hex_4f.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_bijective
import Theorems.hex_bb.hex_85.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp
import Theorems.hex_f9.hex_39.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_comp_hom
import Theorems.hex_bf.hex_34.Thm_GroundTheory_Arith_Etale_pullbackUnitApp_res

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.Model.PullbackBasis
variable {X : Scheme.{u}}
variable {T Z : Scheme.{u}}
open GroundTheory.Arith.Etale (pullbackUnitApp pullbackUnitApp_res pullbackUnitApp_comp
  pullbackUnitApp_comp_hom pullbackUnitApp_bijective)

theorem P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_pullbackStructureIso_inv_one_583cdd7a3be1 (g : T ⟶ Z) :
    (pullbackStructureIso g).inv.app (g ⁻¹ᵁ ⊤) (unitFn (g ⁻¹ᵁ ⊤) 1) =
      pullbackUnitApp g (structureModule Z) ⊤ (unitFn ⊤ 1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Model».«PullbackBasis».«pullbackStructureIso_inv_one» := P2M_GroundTheory_Heights__Heights_Model_PullbackBasis_pullbackStructureIso_inv_one_583cdd7a3be1
