-- Prove2me | Theorems.hex_e9.hex_51.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Num_GeoModel_intNumL_ofFn__5523f08b0475
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Num_GeoModel_intNumL_ofFn__5523f08b0475
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:58:32.510123+00:00
-- url     : https://prove2.me/theorems/e9513809-22af-5965-92a5-4abe9cc9bfb6
-- title:
--   P2 M Global Theory Companion Theory Ar Num Geo Model int Num L of Fn  5523f08b0475: P2 M Global Theory Companion Theory Ar Num Geo Model int Num L of Fn  5523f08b0475
-- statement:
--   The P2 M Global Theory Companion Theory Ar Num Geo Model int Num L of Fn  5523f08b0475 construction uses the P2 M Global Theory Companion Theory Ar Num Geo Model int Num L of Fn  5523f08b0475 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootModelGeometricGenericNumber.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/RootModelGeometricGenericNumber.lean#L13-L16

import Mathlib
import Definitions.hex_78.hex_97.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_LocalAtPlaces
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_08.hex_57.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_LogIntegralEqGenericIntersectionStatement
import Definitions.hex_82.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PNumericalSegre
import Definitions.hex_3b.hex_55.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelGeometricGenericNumber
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.GeoModel
variable {Ψ : Type} [Fintype Ψ] {N : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Num_GeoModel_intNumL_ofFn__5523f08b0475 {K : Type} [DecidableEq K] {ι : K → Type} (F : Type) [Field F] (Q : Ideal (MRing ι F)) {n : ℕ}
    (b : Fin n → K → ℤ) : intNumL F Q (List.ofFn b) = intNum F Q b := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Num».«GeoModel».«intNumL_ofFn'» := P2M_GlobalTheory_CompanionTheory_Ar_Num_GeoModel_intNumL_ofFn__5523f08b0475
