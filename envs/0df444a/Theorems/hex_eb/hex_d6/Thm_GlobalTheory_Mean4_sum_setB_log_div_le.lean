-- Prove2me | Theorems.hex_eb.hex_d6.Thm_GlobalTheory_Mean4_sum_setB_log_div_le
-- name    : GlobalTheory.Mean4.sum_setB_log_div_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:50:53.492698+00:00
-- url     : https://prove2.me/theorems/ebd67a36-75bb-52a7-a24d-69abc0a54e2e
-- title:
--   Mean4: sum set B log div le
-- statement:
--   The Mean4 construction uses the sum set B log div le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumSetBLogDivLe.lean#L12-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumSetBLogDivLe.lean#L12-L40

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_dc.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSubOneLeThreeMulLogAddOne
import Definitions.hex_ca.hex_04.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_BadCount
import Definitions.hex_fa.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSetBLogDivLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.sum_setB_log_div_le {D : D7} (Y : ShimX D.what₂.Tau) (hF : FewBad Y) (B : ℝ) (hB : 48 ≤ B) :
    (∀ p ∈ setB Y B, p.Prime) ∧
      ∑ p ∈ setB Y B, Real.log p / ((p : ℝ) - 1) ≤ 4 * Real.log B + Real.log D.host.rdE / 12 := by sorry
