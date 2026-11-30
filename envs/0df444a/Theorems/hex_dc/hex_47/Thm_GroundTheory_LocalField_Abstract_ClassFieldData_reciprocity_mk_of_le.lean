-- Prove2me | Theorems.hex_dc.hex_47.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_reciprocity_mk_of_le
-- name    : GroundTheory.LocalField.Abstract.ClassFieldData.reciprocity_mk_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:27:11.380207+00:00
-- url     : https://prove2.me/theorems/dc470559-5db1-4d0f-8a63-440e2c27eb66
-- title:
--   Class Field Data: reciprocity mk of le
-- statement:
--   The Class Field Data construction uses the reciprocity mk of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L117-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L117-L127

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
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
variable {K L : OpenSubgroup G}

theorem GroundTheory.LocalField.Abstract.ClassFieldData.reciprocity_mk_of_le {L' : OpenSubgroup G} (hLK : L ≤ K)
    [((L : Subgroup G).subgroupOf K).Normal] (hL'K : L' ≤ K) [((L' : Subgroup G).subgroupOf K).Normal]
    (hLL' : L ≤ L') (x : (K : Subgroup G)) (a : fixedModule A (K : Subgroup G))
    (h : D.reciprocity hLK hax (x : (K : Subgroup G) ⧸ (L : Subgroup G).subgroupOf K) =
      (a : tateZero A (K : Subgroup G) (L : Subgroup G))) :
    D.reciprocity hL'K hax (x : (K : Subgroup G) ⧸ (L' : Subgroup G).subgroupOf K) =
      (a : tateZero A (K : Subgroup G) (L' : Subgroup G)) := by sorry
