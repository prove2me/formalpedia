-- Prove2me | Theorems.hex_e2.hex_d6.Thm_GlobalTheory_GenCoef_lower_mem_closure_of_parts
-- name    : GlobalTheory.GenCoef.lower_mem_closure_of_parts
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T16:56:57.127489+00:00
-- url     : https://prove2.me/theorems/e2d6925b-474b-50a9-b158-72a164e8e73f
-- title:
--   Gen Coef: lower mem closure of parts
-- statement:
--   The Gen Coef construction uses the lower mem closure of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericRowCoefMemCoefAlgebraOfDomain.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericRowCoefMemCoefAlgebraOfDomain.lean#L44-L45

import Mathlib
import Definitions.hex_57.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubst
import Definitions.hex_76.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChange
import Definitions.hex_0f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDualWeylWeightProjector
import Definitions.hex_f0.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RowSubstDualWeylExpressibleMatrixMulClosedStatement
import Definitions.hex_bb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyDiagonalEqSumComponentsStatement
import Definitions.hex_82.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerRowOperatorMemDualWeylEndSubalgebraStatement
import Definitions.hex_57.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyTransvectionEqSumStatement
import Definitions.hex_10.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeLeOfMemDualWeylLatticeStatement
import Definitions.hex_3a.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddStrictLowerMemClosureTransvectionStatement
import Definitions.hex_d3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneAddStrictUpperMemClosureTransvectionStatement
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericGaussFactorisationCoeffSmulInjectiveStatement
import Definitions.hex_93.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixRowSubstitutionPolyEqEvalGenericRowSubstitStatement
import Definitions.hex_50.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRowSubstitutionCoeffExponentLeDegreeStatement
import Definitions.hex_8f.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericRowCoefMemCoefAlgebraOfDomain
import Theorems.hex_d5.hex_cd.Thm_GlobalTheory_LiftsToDetOne_transvection
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.GradedWeylDivisibility
open GlobalTheory GlobalTheory.GenCoef

theorem GlobalTheory.GenCoef.lower_mem_closure_of_parts : ∀ (R : Type) [CommRing R] (N : ℕ) (c : Matrix (Fin N) (Fin N) R), (∀ a b, a ≤ b → c a b = 0) →
    1 + c ∈ Submonoid.closure {M | ∃ (a b : Fin N) (r : R), a ≠ b ∧ M = Matrix.transvection a b r} := by sorry
