-- Prove2me | Theorems.hex_e9.hex_9b.Thm_GroundTheory_LocalField_normGroupOrderIso_apply
-- name    : GroundTheory.LocalField.normGroupOrderIso_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T16:16:54.909164+00:00
-- url     : https://prove2.me/theorems/e99b2fe7-67d3-57e2-a7a8-1ed10688af4c
-- title:
--   Local Field: norm Group Order Iso apply
-- statement:
--   The Local Field construction uses the norm Group Order Iso apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/NormCorrespondence.lean#L95-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/NormCorrespondence.lean#L95-L98

import Mathlib
import Definitions.hex_4e.hex_94.Def_GroundTheory_LocalFields_LocalArtinMap
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

theorem GroundTheory.LocalField.normGroupOrderIso_apply (L : finiteAbelianExtensions K Ω) :
    (OrderDual.ofDual (normGroupOrderIso K Ω L)).1 =
      (have := L.2.1; (normUnits K (L : IntermediateField K Ω)).range) := by sorry
