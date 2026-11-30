-- Prove2me | Theorems.hex_e7.hex_b4.Thm_GroundTheory_LocalField_Abstract_isAbelianExtension_maxAbelian
-- name    : GroundTheory.LocalField.Abstract.isAbelianExtension_maxAbelian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:27:42.917927+00:00
-- url     : https://prove2.me/theorems/e7b41ac9-1a7f-4004-b14f-325da5ee998d
-- title:
--   Abstract: is Abelian Extension max Abelian
-- statement:
--   The Abstract construction uses the is Abelian Extension max Abelian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L65-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean#L65-L66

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
variable {G : Type*} [Group G] [TopologicalSpace G]
variable {K L : OpenSubgroup G}
variable [IsTopologicalGroup G]

theorem GroundTheory.LocalField.Abstract.isAbelianExtension_maxAbelian (hLK : L ≤ K) : IsAbelianExtension K (maxAbelian hLK) := by sorry
