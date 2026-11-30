-- Prove2me | Theorems.hex_fb.hex_05.Thm_BaseChangeColon_PlField_ex_le
-- name    : BaseChangeColon.PlField.ex_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:02:32.453316+00:00
-- url     : https://prove2.me/theorems/fb05e083-5233-5cde-8e49-5fcd1aa2a523
-- title:
--   Pl Field: ex le
-- statement:
--   The Pl Field construction uses the ex le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntNumLComapBaseExtension.lean#L65-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/IdealCycleValues/IntNumLComapBaseExtension.lean#L65-L78

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_4f.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PEventualValueFacts
import Definitions.hex_a0.hex_0b.Def_Development_WeilBound_CoreStatements_IdealCycleValues_IntNumLComapBaseExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GroundTheory.Heights₂.Heights.ModelLeaves
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm IsArithVar IsHorizontal mcPts mCoordIdeal IsIntersectionFamily IsIntersectionSystem IntersectionSystem ptsIntegral geoNum charOf recR arInt ChartBundle chartRing)
open BaseChangeColon BaseChangeColon.PlField
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type}

theorem BaseChangeColon.PlField.ex_le {c : ∀ k, ι k} {n : ℕ} {d : (Σ k, ι k) →₀ ℕ} (h : ∀ k, n ≤ d ⟨k, c k⟩) : ex c n ≤ d := by sorry
