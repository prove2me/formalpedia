-- Prove2me | Theorems.hex_f2.hex_7d.Thm_GlobalTheory_ThetaSplit_mulBy_one
-- name    : GlobalTheory.ThetaSplit.mulBy_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:05:10.38786+00:00
-- url     : https://prove2.me/theorems/f27d6834-646f-53ab-bf35-f79af20fc5c4
-- title:
--   Theta Split: mul By one
-- statement:
--   The Theta Split construction uses the mul By one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaValuesVanishAtOddSplitPrime.lean#L141-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaValuesVanishAtOddSplitPrime.lean#L141-L142

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_66.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaPointsIntegralNormConjugateLawsStatement
import Definitions.hex_c0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_CoeffSubstInvMemOfTwoLeOrder
import Definitions.hex_dd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaValuesVanishAtOddSplitPrime
import Theorems.hex_4c.hex_bd.Thm_Formalism_L2_Th1_G_mulBy_one
import Theorems.hex_c6.hex_67.Thm_GlobalTheory_CMEndo_mulBy_one
import Theorems.hex_7f.hex_0f.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_mulBy_one
import Theorems.hex_2e.hex_b1.Thm_PI_UnitaryGroupMassFormula_PhDualGram_mulBy_one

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
open GlobalTheory GlobalTheory.ThetaSplit
variable {p : ℕ} [Fact p.Prime] (g : GL3Theta.G1 p) {σ : Type*}

theorem GlobalTheory.ThetaSplit.mulBy_one (h : g.Ok) (i : σ) : g.mulBy 1 (GL3Theta.Xv i) = GL3Theta.Xv i := by sorry
