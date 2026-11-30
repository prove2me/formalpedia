-- Prove2me | Theorems.hex_df.hex_f1.Thm_GlobalTheory_EvenTheta_intSer_of_sq_main
-- name    : GlobalTheory.EvenTheta.intSer_of_sq_main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:06:01.577147+00:00
-- url     : https://prove2.me/theorems/dff14f3a-ac24-58ef-acc7-b853d875a3cb
-- title:
--   Even Theta: int Ser of sq main
-- statement:
--   The Even Theta construction uses the int Ser of sq main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicComplexIntegralOfSqIntegralOdd.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PadicComplexIntegralOfSqIntegralOdd.lean#L55-L57

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_3d.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicComplexIntegralOfSqIntegralOdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.EvenTheta

theorem GlobalTheory.EvenTheta.intSer_of_sq_main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ H : PowerSeries ℂ_[p],
    PowerSeries.constantCoeff H = 1 → IntSer (H ^ 2) → IntSer H := by sorry
