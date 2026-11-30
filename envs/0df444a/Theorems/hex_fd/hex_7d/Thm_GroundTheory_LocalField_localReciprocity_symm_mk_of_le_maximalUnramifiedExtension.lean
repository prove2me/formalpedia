-- Prove2me | Theorems.hex_fd.hex_7d.Thm_GroundTheory_LocalField_localReciprocity_symm_mk_of_le_maximalUnramifiedExtension
-- name    : GroundTheory.LocalField.localReciprocity_symm_mk_of_le_maximalUnramifiedExtension
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:41:59.072138+00:00
-- url     : https://prove2.me/theorems/fd7dd11b-1552-5099-a9b9-f4ac8e8a4385
-- title:
--   Local Field: local Reciprocity symm mk of le maximal Unramified Extension
-- statement:
--   The Local Field construction uses the local Reciprocity symm mk of le maximal Unramified Extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityFinite.lean#L160-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityFinite.lean#L160-L180

import Mathlib
import Definitions.hex_24.hex_44.Def_GroundTheory_LocalFields_LocalAxiom
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsGalois K L]

theorem GroundTheory.LocalField.localReciprocity_symm_mk_of_le_maximalUnramifiedExtension
    (hL : L ≤ maximalUnramifiedExtension K Ω) (x : Kˣ) :
    (localReciprocity L).symm (x : Kˣ ⧸ (normUnits K L).range) =
      Abelianization.of (unramifiedFrobenius K Ω L) ^ ord (x : K) := by sorry
