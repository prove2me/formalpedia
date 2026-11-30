-- Prove2me | Theorems.hex_f0.hex_69.Thm_P2M_PositivityTheory_Xgp_sq_diag_nonempty___6c85fa80f747
-- name    : P2M_PositivityTheory_Xgp_sq_diag_nonempty___6c85fa80f747
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:04:22.716212+00:00
-- url     : https://prove2.me/theorems/f069ff18-1b35-5c84-9c5f-c9972151fbcf
-- title:
--   P2 M Positivity Theory Xgp sq diag nonempty   6c85fa80f747: P2 M Positivity Theory Xgp sq diag nonempty   6c85fa80f747
-- statement:
--   The P2 M Positivity Theory Xgp sq diag nonempty   6c85fa80f747 construction uses the P2 M Positivity Theory Xgp sq diag nonempty   6c85fa80f747 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDiag.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XSqDiag.lean#L134-L137

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_f8.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PDiagPull
import Definitions.hex_77.hex_48.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XSqDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.sq_diag
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {d : ℕ} {k₀ : K}
  {xi2 : K → ℤ} (Q : AlgSq P d k₀ xi2)

theorem P2M_PositivityTheory_Xgp_sq_diag_nonempty___6c85fa80f747 (Q : AlgSq P d k₀ xi2) (k : K) : Nonempty (ι k) := by sorry

alias «PositivityTheory».«Xgp».«sq_diag».«nonempty_ι» := P2M_PositivityTheory_Xgp_sq_diag_nonempty___6c85fa80f747
