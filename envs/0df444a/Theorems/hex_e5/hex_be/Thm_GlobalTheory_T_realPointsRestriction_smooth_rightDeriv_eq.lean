-- Prove2me | Theorems.hex_e5.hex_be.Thm_GlobalTheory_T_realPointsRestriction_smooth_rightDeriv_eq
-- name    : GlobalTheory.T.realPointsRestriction_smooth_rightDeriv_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T01:32:53.29692+00:00
-- url     : https://prove2.me/theorems/e5be0ecb-287e-5919-b1df-f44918892639
-- title:
--   T: real Points Restriction smooth right Deriv eq
-- statement:
--   The T construction uses the real Points Restriction smooth right Deriv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealPointsRestrictionSmoothRightDerivEqStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealPointsRestrictionSmoothRightDerivEqStatement.lean#L10-L11

import Mathlib
import Definitions.hex_e0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPointsRestrictionSmoothRightDerivEq
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlRes
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsExpLieAlgebraComplexUnits
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_9c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPointsRestrictionSmoothRightDerivEqStatement
import Theorems.hex_63.hex_7c.Thm_GlobalTheory_HCA_glH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.HCA GroundTheory.Automorphic
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.realPointsRestriction_smooth_rightDeriv_eq : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), ∀ φ : Sm E a, ∀ x, (glH E a).IsSmoothFun (glRes φ.1 x) ∧ ∀ X : glL E a, (glH E a).rightDeriv X (glRes φ.1 x) = glRes (lie E a (toL X.1) φ).1 x := by sorry
