-- Prove2me | Theorems.hex_de.hex_99.Thm_P2M_PositivityTheory_Xgp_fib_hess_tl_succ__648af471b896
-- name    : P2M_PositivityTheory_Xgp_fib_hess_tl_succ__648af471b896
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:56:00.755889+00:00
-- url     : https://prove2.me/theorems/de99c0af-1821-5ab1-8348-23c5bef2e643
-- title:
--   P2 M Positivity Theory Xgp fib hess tl succ  648af471b896: P2 M Positivity Theory Xgp fib hess tl succ  648af471b896
-- statement:
--   The P2 M Positivity Theory Xgp fib hess tl succ  648af471b896 construction uses the P2 M Positivity Theory Xgp fib hess tl succ  648af471b896 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XFibHess.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XFibHess.lean#L33-L37

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_bf.hex_c6.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_SecondDerivativeOfEventuallyEq
import Definitions.hex_c4.hex_94.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XFibHess
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_hess

theorem P2M_PositivityTheory_Xgp_fib_hess_tl_succ__648af471b896 (d : ℕ) (j : Fin d) :
    tl d (Complex.I • Pi.single j.succ 1) = Complex.I • Pi.single j 1 := by sorry

alias «PositivityTheory».«Xgp».«fib_hess».«tl_succ'» := P2M_PositivityTheory_Xgp_fib_hess_tl_succ__648af471b896
