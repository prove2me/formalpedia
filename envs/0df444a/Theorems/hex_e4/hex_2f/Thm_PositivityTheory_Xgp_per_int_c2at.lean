-- Prove2me | Theorems.hex_e4.hex_2f.Thm_PositivityTheory_Xgp_per_int_c2at
-- name    : PositivityTheory.Xgp.per_int.c2at
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:43:40.759675+00:00
-- url     : https://prove2.me/theorems/e42fe43b-2b89-4b1e-ab58-9108d792f918
-- title:
--   per int: c2at
-- statement:
--   The per int construction uses the c2at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XPerInt.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XPerInt.lean#L23-L28

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_74.hex_4d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerPoint
import Definitions.hex_37.hex_1d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPolyDelta
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_67.hex_22.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerInt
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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_int

theorem PositivityTheory.Xgp.per_int.c2at {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (U : Set X) (hU : IsOpen U)
    (th : LocPot X) (ph : X → ℝ) (hth : IsPotential A th) (hph : A.SmoothOn U ph) (x : X) (k : Fin A.n)
    {y : Fin e → ℂ} (hy : y ∈ (A.chart k).target ∩ (A.chart k).symm ⁻¹' (th.U x ∩ U)) :
    ContDiffAt ℝ 2 ((th + LocPot.ofFun ph).φ x ∘ (A.chart k).symm) y := by sorry
