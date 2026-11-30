-- Prove2me | Theorems.hex_f7.hex_2b.Thm_SquareStatements_alg_of
-- name    : SquareStatements.alg_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:51:17.743786+00:00
-- url     : https://prove2.me/theorems/f72bea90-1746-50d2-9f84-1c62ed17d4aa
-- title:
--   Square Statements: alg of
-- statement:
--   The Square Statements construction uses the alg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/IsMultiHomogRenameBaseInc.lean#L57-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MultihomogeneousSquares/IsMultiHomogRenameBaseInc.lean#L57-L84

import Definitions.hex_5f.hex_4c.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_AntisymmetryFibreSquares
import Definitions.hex_76.hex_f8.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_FiniteEtaleSurjectiveOfPullback
import Definitions.hex_a7.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentresStatement
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_7c.hex_f2.Def_Development_WeilBound_CoreStatements_MultihomogeneousSquares_IsMultiHomogRenameBaseInc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SquareStatements
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB

theorem SquareStatements.alg_of : StEmb → StForm → StAlg := by sorry
