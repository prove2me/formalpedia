-- Prove2me | Theorems.hex_f3.hex_0f.Thm_P2M_PositivityTheory_Xgp_sq_dens_potH___ef4a34193d54
-- name    : P2M_PositivityTheory_Xgp_sq_dens_potH___ef4a34193d54
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:57:56.380416+00:00
-- url     : https://prove2.me/theorems/f30f4733-c65b-5ae8-abee-a0f91ef13f4a
-- title:
--   P2 M Positivity Theory Xgp sq dens pot H   ef4a34193d54: P2 M Positivity Theory Xgp sq dens pot H   ef4a34193d54
-- statement:
--   The P2 M Positivity Theory Xgp sq dens pot H   ef4a34193d54 construction uses the P2 M Positivity Theory Xgp sq dens pot H   ef4a34193d54 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDens.lean#L206-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDens.lean#L206-L207

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_0f.hex_83.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_CovLog
import Definitions.hex_64.hex_df.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_dens
open scoped ComplexOrder ContDiff
variable {d : ℕ} {σ : Type} [Fintype σ] {SY : AnSys (d + 1) σ} {a₀ : σ} {ε : σ → ℤ} (Q : AnSq SY a₀ ε)

theorem P2M_PositivityTheory_Xgp_sq_dens_potH___ef4a34193d54 {e : ℕ} {τ : Type} (S : AnSys e τ) (a : τ) (x y : S.X) :
    (S.potH a).φ x y = (S.th a).φ x y + S.ph a y := by sorry

alias «PositivityTheory».«Xgp».«sq_dens».«potH_φ» := P2M_PositivityTheory_Xgp_sq_dens_potH___ef4a34193d54
