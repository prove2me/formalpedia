-- Prove2me | Theorems.hex_e0.hex_e2.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_FrobeniusLift_coe_field
-- name    : GroundTheory.LocalField.Abstract.ClassFieldData.FrobeniusLift.coe_field
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T02:28:13.826567+00:00
-- url     : https://prove2.me/theorems/e0e2a778-6966-497b-ac78-ba73551d0d49
-- title:
--   Frobenius Lift: coe field
-- statement:
--   The Frobenius Lift construction uses the coe field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/Reciprocity.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/Reciprocity.lean#L66-L68

import Mathlib
import Definitions.hex_be.hex_47.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_UniqueQuotientSubgroupOfSelf
import Definitions.hex_26.hex_0b.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Frobenius
import Definitions.hex_24.hex_6e.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Unramified
import Definitions.hex_4d.hex_5b.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Reciprocity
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
open ProfiniteInteger
open GroundTheory.LocalField.Abstract.ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  (D : ClassFieldData G A)
variable {D} {K L : OpenSubgroup G}
open GroundTheory.LocalField.Abstract.ClassFieldData.FrobeniusLift
variable (hLK : L ≤ K) [((L : Subgroup G).subgroupOf K).Normal] (s : D.FrobeniusLift K)

theorem GroundTheory.LocalField.Abstract.ClassFieldData.FrobeniusLift.coe_field : ((s.field L hLK : OpenSubgroup G) : Subgroup G) =
    frobeniusClosure D.deg L s.elt := by sorry
