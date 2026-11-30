-- Prove2me | Theorems.hex_ea.hex_16.Thm_GlobalTheory_FockAnalytic_omAct_pow_bound
-- name    : GlobalTheory.FockAnalytic.omAct_pow_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:21:50.561708+00:00
-- url     : https://prove2.me/theorems/ea16da8a-4e82-57e3-99f3-bd154912b9de
-- title:
--   Fock Analytic: om Act pow bound
-- statement:
--   The Fock Analytic construction uses the om Act pow bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionPowAnalyticVectorNormLe.lean#L117-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionPowAnalyticVectorNormLe.lean#L117-L136

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_e6.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockNormBoundsMulXPderivStatement
import Definitions.hex_67.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionPowAnalyticVectorNormLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.FockAnalytic
variable {p q r s : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : Pol p q r s →ₗ[ℂ] H}

theorem GlobalTheory.FockAnalytic.omAct_pow_bound (h : IsFockIP ι) (Y : Matrix (Ln p q r s) (Ln p q r s) ℂ) (d m : ℕ)
    (hm : d ≤ 2 * m) (P : Pol p q r s) (hP : P.totalDegree ≤ d) (k : ℕ) :
    ((omAct p q r s Y ^ k) P).totalDegree ≤ d + 2 * k ∧
      ‖ι ((omAct p q r s Y ^ k) P)‖ ≤
        (2 * ∑ l, ∑ l', ‖Y l l'‖) ^ k * ((m + 1).ascFactorial k : ℝ) * ‖ι P‖ := by sorry
