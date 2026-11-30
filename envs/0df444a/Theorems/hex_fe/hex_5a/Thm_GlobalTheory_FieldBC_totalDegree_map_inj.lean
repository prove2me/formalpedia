-- Prove2me | Theorems.hex_fe.hex_5a.Thm_GlobalTheory_FieldBC_totalDegree_map_inj
-- name    : GlobalTheory.FieldBC.totalDegree_map_inj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:12:19.758378+00:00
-- url     : https://prove2.me/theorems/fe5a0aa4-627d-5fc6-8788-c13d8ca93de1
-- title:
--   Field BC: total Degree map inj
-- statement:
--   The Field BC construction uses the total Degree map inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ConnectionPolynomialExpressionCoeffFieldExtensio.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ConnectionPolynomialExpressionCoeffFieldExtensio.lean#L10-L14

import Mathlib
import Definitions.hex_02.hex_70.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LeCovCoeff
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_3e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ConnectionPolynomialExpressionCoeffFieldExtensio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.FieldBC
set_option autoImplicit false
open GlobalTheory GlobalTheory.FieldBC

theorem GlobalTheory.FieldBC.totalDegree_map_inj {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (hf : Function.Injective f) (P : MvPolynomial σ R) :
    (MvPolynomial.map f P).totalDegree = P.totalDegree := by sorry
