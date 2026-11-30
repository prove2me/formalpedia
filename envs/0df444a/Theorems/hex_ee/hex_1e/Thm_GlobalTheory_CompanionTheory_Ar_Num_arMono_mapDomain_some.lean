-- Prove2me | Theorems.hex_ee.hex_1e.Thm_GlobalTheory_CompanionTheory_Ar_Num_arMono_mapDomain_some
-- name    : GlobalTheory.CompanionTheory.Ar.Num.arMono_mapDomain_some
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:09:57.116177+00:00
-- url     : https://prove2.me/theorems/ee1e0b51-ecad-5289-93d3-af23ce59a47c
-- title:
--   Num: ar Mono map Domain some
-- statement:
--   The Num construction uses the ar Mono map Domain some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/DegreeEqCardToMultiset.lean#L31-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/DegreeEqCardToMultiset.lean#L31-L65

import Mathlib
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MassFormulaConjugationAction
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_7a.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_DegreeEqCardToMultiset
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.arMono_mapDomain_some {Ψ : Type} [Fintype Ψ] {N : ℕ} (M : RootModel Ψ N)
    (II : IntersectionSystem) (hII : IsIntersectionSystem II) (t : ℝ) (μ : Ψ × Fin N →₀ ℕ)
    (hμ : μ.degree = dimFl Ψ N + 1) :
    M.arMono II t (Finsupp.mapDomain some μ) =
      arList (II M.K M.ι) M.P (μ.toMultiset.map (M.x t)).toList / (M.δ : ℝ) := by sorry
