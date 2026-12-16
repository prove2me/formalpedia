-- Prove2me | Theorems.hex_e5.hex_3c.Thm_GlobalTheory_RegCommutant_exists_not_commute_of_two_le_finrank
-- name    : GlobalTheory.RegCommutant.exists_not_commute_of_two_le_finrank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:33:40.838825+00:00
-- url     : https://prove2.me/theorems/e53c913b-653e-542e-8e58-c8204084233e
-- title:
--   Reg Commutant: exists not commute of two le finrank
-- statement:
--   The Reg Commutant construction uses the exists not commute of two le finrank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyEqOfSeparableCommutantComm.lean#L8-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NatDegreeMinpolyEqOfSeparableCommutantComm.lean#L8-L22

import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_f7.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenspacesOfSeparableMinpoly
import Definitions.hex_82.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NatDegreeMinpolyEqOfSeparableCommutantComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical ComplexOrder
open GlobalTheory GlobalTheory.RegCommutant

theorem GlobalTheory.RegCommutant.exists_not_commute_of_two_le_finrank {K E : Type} [Field K] [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] (h : 2 ≤ Module.finrank K E) :
    ∃ S₁ S₂ : Module.End K E, S₁ * S₂ ≠ S₂ * S₁ := by sorry
