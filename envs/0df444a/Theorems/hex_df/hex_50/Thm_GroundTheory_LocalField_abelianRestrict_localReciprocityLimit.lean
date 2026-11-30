-- Prove2me | Theorems.hex_df.hex_50.Thm_GroundTheory_LocalField_abelianRestrict_localReciprocityLimit
-- name    : GroundTheory.LocalField.abelianRestrict_localReciprocityLimit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:06:15.472147+00:00
-- url     : https://prove2.me/theorems/df50883b-a7c2-5fdf-905b-72cf7513dfbf
-- title:
--   Local Field: abelian Restrict local Reciprocity Limit
-- statement:
--   The Local Field construction uses the abelian Restrict local Reciprocity Limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityUniversal.lean#L313-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityUniversal.lean#L313-L317

import Mathlib
import Definitions.hex_ea.hex_7c.Def_GroundTheory_LocalFields_LocalReciprocityFinite
import Definitions.hex_b1.hex_df.Def_GroundTheory_LocalFields_LocalReciprocityUniversal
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
  [IsMulCommutative (L ≃ₐ[K] L)]

theorem GroundTheory.LocalField.abelianRestrict_localReciprocityLimit (x : Kˣ) :
    abelianRestrict L (localReciprocityLimit K Ω x) =
      (localReciprocityAbelian L).symm (x : Kˣ ⧸ (normUnits K L).range) := by sorry
