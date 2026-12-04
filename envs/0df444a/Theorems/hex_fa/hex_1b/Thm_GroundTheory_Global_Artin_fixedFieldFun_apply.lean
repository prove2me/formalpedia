-- Prove2me | Theorems.hex_fa.hex_1b.Thm_GroundTheory_Global_Artin_fixedFieldFun_apply
-- name    : GroundTheory.Global.Artin.fixedFieldFun_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:54:46.489229+00:00
-- url     : https://prove2.me/theorems/fa1b7844-ca5d-5841-9c6a-a32629b1ff2b
-- title:
--   Artin: fixed Field Fun apply
-- statement:
--   The Artin construction uses the fixed Field Fun apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/InductionLocal.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/InductionLocal.lean#L39-L41

import Mathlib
import Definitions.hex_24.hex_e3.Def_GroundTheory_GlobalFields_Artin_InductionFrobenius
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
open GroundTheory GroundTheory.Global GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K))
omit [IsGalois K L]

theorem GroundTheory.Global.Artin.fixedFieldFun_apply (f : H → ℂ) (h : H) :
    fixedFieldFun H f (fixedFieldMulEquiv H h) = f h := by sorry
