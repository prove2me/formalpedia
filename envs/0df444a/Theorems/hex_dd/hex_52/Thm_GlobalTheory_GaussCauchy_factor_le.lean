-- Prove2me | Theorems.hex_dd.hex_52.Thm_GlobalTheory_GaussCauchy_factor_le
-- name    : GlobalTheory.GaussCauchy.factor_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:42:23.201237+00:00
-- url     : https://prove2.me/theorems/dd523fae-1f2c-55e4-b544-145ff8e19d83
-- title:
--   Gauss Cauchy: factor le
-- statement:
--   The Gauss Cauchy construction uses the factor le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MonomialDerivCauchyBoundGaussianGrowth.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MonomialDerivCauchyBoundGaussianGrowth.lean#L11-L25

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_a3.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialDerivCauchyBoundGaussianGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.GaussCauchy

theorem GlobalTheory.GaussCauchy.factor_le (A B : ℝ) (hA : 0 < A) (n : ℕ) (hn : (n : ℝ) ≤ 2 * B) :
    ((n.factorial : ℝ)) ^ 2 * Real.exp n / (A * n / Real.pi) ^ n
      ≤ (2 * Real.exp 1 * Real.pi * B / A) ^ n := by sorry
