-- Prove2me | Theorems.hex_e3.hex_fc.Thm_GlobalTheory_SubKur_norm_pow_l_pow_sub_le
-- name    : GlobalTheory.SubKur.norm_pow_l_pow_sub_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:01:08.432419+00:00
-- url     : https://prove2.me/theorems/e3fcfcfb-261f-5bbe-82bb-bdc89d21263b
-- title:
--   Sub Kur: norm pow l pow sub le
-- statement:
--   The Sub Kur construction uses the norm pow l pow sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedSubfieldCriterion.lean#L70-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UnramifiedSubfieldCriterion.lean#L70-L84

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_3f.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_TranslateProduct
import Definitions.hex_8b.hex_d1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementC
import Definitions.hex_02.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementK
import Definitions.hex_09.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedSubfieldCriterion
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SubKur
open PowerSeries GlobalTheory.Honda Formalism.L2.Th1.CM Filter Topology
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.SubKur.norm_pow_l_pow_sub_le (l : ℕ) (hl : ‖(l : K)‖ ≤ 1) {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hab : ‖a - b‖ ≤ ‖(l : K)‖) (m : ℕ) :
    ‖a ^ (l ^ m) - b ^ (l ^ m)‖ ≤ ‖(l : K)‖ ^ m * ‖a - b‖ := by sorry
