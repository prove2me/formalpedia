-- Prove2me | Theorems.hex_e1.hex_20.Thm_GlobalTheory_UnifVal_isUnit_iff_v_eq_one
-- name    : GlobalTheory.UnifVal.isUnit_iff_v_eq_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:13:35.256186+00:00
-- url     : https://prove2.me/theorems/e1206c80-7e43-5ae0-87e5-874b456ac346
-- title:
--   Unif Val: is Unit iff v eq one
-- statement:
--   The Unif Val construction uses the is Unit iff v eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUniformiserAtIffAdicCompletionIsUnifAt.lean#L11-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUniformiserAtIffAdicCompletionIsUnifAt.lean#L11-L36

import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_b0.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUniformiserAtIffAdicCompletionIsUnifAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal Neutral.B1
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.UnifVal
variable {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

theorem GlobalTheory.UnifVal.isUnit_iff_v_eq_one (a : v.adicCompletionIntegers K) :
    IsUnit a ↔ Valued.v (a : v.adicCompletion K) = 1 := by sorry
