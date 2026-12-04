-- Prove2me | Theorems.hex_e6.hex_31.Thm_GlobalTheory_T_exists_thetaKeyDatum_known_value_rat
-- name    : GlobalTheory.T.exists_thetaKeyDatum_known_value_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:34:45.16665+00:00
-- url     : https://prove2.me/theorems/e631f157-2571-58ff-bc76-4337453f5bfa
-- title:
--   T: exists theta Key Datum known value rat
-- statement:
--   The T construction uses the exists theta Key Datum known value rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsThetaKeyDatumKnownValueRatStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsThetaKeyDatumKnownValueRatStatement.lean#L13-L14

import Mathlib
import Definitions.hex_c0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsThetaKeyDatumKnownValueRat
import Definitions.hex_2f.hex_39.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_GeomIntSelf
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_4f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsThetaKeyDatumKnownValueRatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.KeyPow GlobalTheory.KeyFam GlobalTheory.ZM GlobalTheory.AbLaw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_thetaKeyDatum_known_value_rat : Out.Laws → ThetaUnifAV → ∀ g : ℕ, 1 ≤ g → ∃ y : KeyIn ℚ, y.P.g = g ∧ Known ℚ y := by sorry
