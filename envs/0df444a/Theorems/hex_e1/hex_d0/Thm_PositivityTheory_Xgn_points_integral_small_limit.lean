-- Prove2me | Theorems.hex_e1.hex_d0.Thm_PositivityTheory_Xgn_points_integral_small_limit
-- name    : PositivityTheory.Xgn.points_integral_small_limit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:25.548047+00:00
-- url     : https://prove2.me/theorems/e1d0c3bb-dfb1-432a-ab16-2cd5b6b03de9
-- title:
--   Xgn: points integral small limit
-- statement:
--   The Xgn construction uses the points integral small limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/PointsIntegralSmallLimit.lean#L299-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/PointsIntegralSmallLimit.lean#L299-L305

import Mathlib
import Definitions.hex_59.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_MetricsProjectionFormulaNef
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_03.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralCongrPotentials
import Definitions.hex_fe.hex_4b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeInt
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_41.hex_1b.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Pullback
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_c2.hex_7c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_PointsIntegralSmallLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.PB

theorem PositivityTheory.Xgn.points_integral_small_limit : Inputs → ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (D : ℕ) (σ : Type) (S : AnSys D σ) (P : Ideal (MRing ι)) (Re : Realis S P) (a₀ : σ) (A : HermLine ι) (w : Fin D → σ), IsSmoothHerm A → A.a = (Re.ref a₀).a → (∀ x, Re.π x ∈ S.open' → Real.log (A.h (Re.R.lift x x)) = Real.log ((Re.ref a₀).h (Re.R.lift x x)) + S.ph a₀ (Re.π x)) → Tendsto (fun t => ptsIntegral P (pot fun j => Re.line (w j) t) (fun z => Real.log (A.h z) - Real.log ((Re.line a₀ t).h z))) (𝓝[>] 0) (𝓝 0) := by sorry
