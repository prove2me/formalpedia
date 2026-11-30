-- Prove2me | Theorems.hex_e2.hex_6a.Thm_GroundTheory_Global_index_range_powMonoidHom_adicCompletion_mul_norm
-- name    : GroundTheory.Global.index_range_powMonoidHom_adicCompletion_mul_norm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:44:55.489122+00:00
-- url     : https://prove2.me/theorems/e26a41db-c7ac-528b-a51a-cf676933b151
-- title:
--   Global: index range pow Monoid Hom adic Completion mul norm
-- statement:
--   The Global construction uses the index range pow Monoid Hom adic Completion mul norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/IndexRangePowMonoidHomAdicCompletionMulNorm.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ExistenceTheorem/IndexRangePowMonoidHomAdicCompletionMulNorm.lean#L18-L26

import Mathlib
import Definitions.hex_08.hex_b6.Def_GroundTheory_GlobalFields_ExistenceTheorem_PowerIndex
import Definitions.hex_f4.hex_c5.Def_GroundTheory_GlobalFields_ExistenceTheorem_LocalPowers
import Definitions.hex_a1.hex_ac.Def_GroundTheory_GlobalFields_IdeleGroups_IndexFormula
import Definitions.hex_04.hex_de.Def_GroundTheory_GlobalFields_IdeleGroups_IndexProductFormula
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_68.hex_e6.Def_GroundTheory_GlobalFields_ExistenceTheorem_IndexRangePowMonoidHomAdicCompletionMulNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] [HasEnoughRootsOfUnity K n]

theorem GroundTheory.Global.index_range_powMonoidHom_adicCompletion_mul_norm (v : HeightOneSpectrum (𝓞 K)) :
    ((powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range.index : ℝ) *
      ‖(n : v.adicCompletion K)‖ = (n : ℝ) ^ 2 := by sorry
