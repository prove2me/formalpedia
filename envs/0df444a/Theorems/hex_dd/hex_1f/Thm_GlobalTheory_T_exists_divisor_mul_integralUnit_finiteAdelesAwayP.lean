-- Prove2me | Theorems.hex_dd.hex_1f.Thm_GlobalTheory_T_exists_divisor_mul_integralUnit_finiteAdelesAwayP
-- name    : GlobalTheory.T.exists_divisor_mul_integralUnit_finiteAdelesAwayP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:02:27.52239+00:00
-- url     : https://prove2.me/theorems/dd1fd85a-ca3d-57d1-b0f3-d5bbc621006c
-- title:
--   T: exists divisor mul integral Unit finite Adeles Away P
-- statement:
--   The T construction uses the exists divisor mul integral Unit finite Adeles Away P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDivisorMulIntegralUnitFiniteAdelesAwayPStatement.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDivisorMulIntegralUnitFiniteAdelesAwayPStatement.lean#L20-L21

import Mathlib
import Definitions.hex_6b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivisorMulIntegralUnitFiniteAdelesAwayP
import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_c9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqPowOfModEqSim
import Definitions.hex_c1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeActionAdelicLatticeStatement
import Definitions.hex_4b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorBundlePullback
import Definitions.hex_a5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuedIntCastLeIff
import Definitions.hex_a7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCompletionEqLatticeVectorAddNsmul
import Definitions.hex_d7.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualLatticeDegreeNeg
import Definitions.hex_b8.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatHermUnitConstant
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqNsmulOfActs
import Definitions.hex_84.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HopfOrderPullbackAlongHom
import Definitions.hex_f0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDivisorMulIntegralUnitFiniteAdelesAwayPStatement
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AV GlobalTheory.AV.AbVar GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKGeo GlobalTheory.LKRes
open ReciprocityTheory.DiscreteGroups.LocalClassField
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_divisor_mul_integralUnit_finiteAdelesAwayP : ∀ (p : ℕ) [Fact p.Prime] (a b : AfP p) (K : ℕ), 0 < K → K.Coprime p → IsIntAf a → IsIntAf b → a * b = (K : AfP p) → ∃ (c : ℕ) (ε ε' : AfP p), c.Coprime p ∧ c ∣ K ∧ IsIntAf ε ∧ IsIntAf ε' ∧ ε * ε' = 1 ∧ a = (c : AfP p) * ε := by sorry
