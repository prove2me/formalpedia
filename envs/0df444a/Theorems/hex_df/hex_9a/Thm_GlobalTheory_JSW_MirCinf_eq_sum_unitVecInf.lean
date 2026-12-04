-- Prove2me | Theorems.hex_df.hex_9a.Thm_GlobalTheory_JSW_MirCinf_eq_sum_unitVecInf
-- name    : GlobalTheory.JSW.MirCinf.eq_sum_unitVecInf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:36:02.788483+00:00
-- url     : https://prove2.me/theorems/df9a3df6-c29b-5a66-9f79-ed7bd3aa89ea
-- title:
--   Mir Cinf: eq sum unit Vec Inf
-- statement:
--   The Mir Cinf construction uses the eq sum unit Vec Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKernelOperatorRowFrequencyColumnTranslate.lean#L143-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsKernelOperatorRowFrequencyColumnTranslate.lean#L143-L156

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_54.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKerOpRowFreqColGL
import Definitions.hex_63.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroup
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanRapidKernelOperatorFinsetSum
import Definitions.hex_40.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKernelOperatorRowFrequencyColumnTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.MirCinf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}

theorem GlobalTheory.JSW.MirCinf.eq_sum_unitVecInf (v : Fin n → Cinf E) :
    v = ∑ j, ∑ w, ((v j w).re • unitVecInf j w 1 + (v j w).im • unitVecInf j w Complex.I) := by sorry
