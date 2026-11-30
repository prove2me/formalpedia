-- Prove2me | Theorems.hex_e8.hex_52.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_eq_reciprocityLimit
-- name    : GroundTheory.LocalField.Abstract.ClassFieldData.eq_reciprocityLimit
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:09:29.273552+00:00
-- url     : https://prove2.me/theorems/e852741e-470c-59d4-804c-abe9484cc93a
-- title:
--   Class Field Data: eq reciprocity Limit
-- statement:
--   The Class Field Data construction uses the eq reciprocity Limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/ReciprocityAbelianizationRestrictReciprocityLimi.lean#L205-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/ReciprocityAbelianizationRestrictReciprocityLimi.lean#L205-L213

import Mathlib
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
import Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.Abstract
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  (D : ClassFieldData G A) (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
variable (K : OpenSubgroup G)
variable {K}

theorem GroundTheory.LocalField.Abstract.ClassFieldData.eq_reciprocityLimit {a : fixedModule A (K : Subgroup G)}
    {σ : TopologicalAbelianization (K : Subgroup G)}
    (h : ∀ (L : OpenSubgroup G) (hL : IsAbelianExtension K L)
      [((L : Subgroup G).subgroupOf K).Normal],
      D.reciprocity hL.le hax (abelianizationRestrict hL σ) =
        (a : tateZero A (K : Subgroup G) (L : Subgroup G))) :
    σ = D.reciprocityLimit hax K a := by sorry
