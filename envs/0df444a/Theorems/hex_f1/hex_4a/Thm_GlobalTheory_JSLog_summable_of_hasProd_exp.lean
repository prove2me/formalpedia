-- Prove2me | Theorems.hex_f1.hex_4a.Thm_GlobalTheory_JSLog_summable_of_hasProd_exp
-- name    : GlobalTheory.JSLog.summable_of_hasProd_exp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T01:31:27.901605+00:00
-- url     : https://prove2.me/theorems/f14a703e-2cdf-5d10-b0c4-809b582b8612
-- title:
--   JSLog: summable of has Prod exp
-- statement:
--   The JSLog construction uses the summable of has Prod exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalRankinSelbergLogarithmFormula.lean#L166-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalRankinSelbergLogarithmFormula.lean#L166-L178

import Mathlib
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLocLConjBound
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_5b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergPartialLPoleAtOneConjStatement
import Definitions.hex_46.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalRankinSelbergLogarithmFormula
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Complex ComplexConjugate NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.JSW
open GlobalTheory GlobalTheory.JSLog
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.JSLog.summable_of_hasProd_exp {ι : Type*} [DecidableEq ι] (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) {P : ℂ}
    (h : HasProd (fun i => ((Real.exp (f i) : ℝ) : ℂ)) P) : Summable f := by sorry
