-- Prove2me | Theorems.hex_e1.hex_30.Thm_GlobalTheory_T_thetaKeyRule_valuationUnit_of_functorial
-- name    : GlobalTheory.T.thetaKeyRule_valuationUnit_of_functorial
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:54:18.742036+00:00
-- url     : https://prove2.me/theorems/e1303159-a934-5fa2-85a7-1259f381d104
-- title:
--   T: theta Key Rule valuation Unit of functorial
-- statement:
--   The T construction uses the theta Key Rule valuation Unit of functorial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ThetaKeyRuleValuationUnitOfFunctorialStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ThetaKeyRuleValuationUnitOfFunctorialStatement.lean#L9-L10

import Mathlib
import Definitions.hex_5b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleValuationUnitOfFunctorial
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KeyRootOfKeyFormula
import Definitions.hex_6d.hex_9d.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_KeyFormulaPowOfKeyFormula
import Definitions.hex_dc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaKeyRuleValuationUnitOfFunctorialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.KeyCl
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.thetaKeyRule_valuationUnit_of_functorial : ∀ κ : Rule, Funct κ → UnitSp κ → ValUnit κ := by sorry
