-- Prove2me | Theorems.hex_e7.hex_e7.Thm_GlobalTheory_ThetaSplit_ex_l
-- name    : GlobalTheory.ThetaSplit.ex_l
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T17:36:32.432268+00:00
-- url     : https://prove2.me/theorems/e7e73d39-a9a0-5f70-93fa-c9e4794a77b8
-- title:
--   Theta Split: ex l
-- statement:
--   The Theta Split construction uses the ex l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaValuesVanishAtOddSplitPrime.lean#L117-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CmThetaValuesVanishAtOddSplitPrime.lean#L117-L127

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_66.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaPointsIntegralNormConjugateLawsStatement
import Definitions.hex_c0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_CoeffSubstInvMemOfTwoLeOrder
import Definitions.hex_dd.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaValuesVanishAtOddSplitPrime
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_fa.hex_e6.Thm_GlobalTheory_CMEndo_ex_l
import Theorems.hex_e3.hex_e0.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_ex_l
import Theorems.hex_94.hex_24.Thm_PI_UnitaryGroupMassFormula_PhGram_ExpandW_ex_l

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

theorem GlobalTheory.ThetaSplit.ex_l (h : g.Ok) : PowerSeries.subst g.l g.ex = PowerSeries.X := by sorry
