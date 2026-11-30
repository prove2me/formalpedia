-- Prove2me | Theorems.hex_f0.hex_c2.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_normGroup_eq_normGroup_iff
-- name    : GroundTheory.LocalField.Abstract.ClassFieldData.normGroup_eq_normGroup_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:47:47.062381+00:00
-- url     : https://prove2.me/theorems/f0c2be53-faa2-5420-8dee-f22f2c165295
-- title:
--   Class Field Data: norm Group eq norm Group iff
-- statement:
--   The Class Field Data construction uses the norm Group eq norm Group iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L213-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L213-L216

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
variable {K L L' : OpenSubgroup G}
include D hax

theorem GroundTheory.LocalField.Abstract.ClassFieldData.normGroup_eq_normGroup_iff (hL : IsAbelianExtension K L) (hL' : IsAbelianExtension K L') :
    normGroup A K L = normGroup A K L' ↔ L = L' := by sorry
