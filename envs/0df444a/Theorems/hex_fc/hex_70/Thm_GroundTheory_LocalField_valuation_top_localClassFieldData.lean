-- Prove2me | Theorems.hex_fc.hex_70.Thm_GroundTheory_LocalField_valuation_top_localClassFieldData
-- name    : GroundTheory.LocalField.valuation_top_localClassFieldData
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:41:33.239387+00:00
-- url     : https://prove2.me/theorems/fc704ce6-8e73-5642-aea9-f65385483ba2
-- title:
--   Local Field: valuation top local Class Field Data
-- statement:
--   The Local Field construction uses the valuation top local Class Field Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityFinite.lean#L143-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityFinite.lean#L143-L151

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

theorem GroundTheory.LocalField.valuation_top_localClassFieldData
    (a : fixedModule Ωˣ ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))) :
    (localClassFieldData K Ω).valuation ⊤ a =
      Multiplicative.ofAdd ((ord ((baseUnitsEquiv a : Kˣ) : K) : ℤ) : ℤ̂) := by sorry
