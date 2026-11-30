-- Prove2me | Theorems.hex_e9.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Num_twist_line
-- name    : GlobalTheory.CompanionTheory.Ar.Num.twist_line
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:59:41.835135+00:00
-- url     : https://prove2.me/theorems/e988c773-548a-59e6-9bac-dcd8d0404881
-- title:
--   Num: twist line
-- statement:
--   The Num construction uses the twist line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsIsometricHermLine.lean#L16-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsIsometricHermLine.lean#L16-L121

import Mathlib
import Definitions.hex_ff.hex_42.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLatFlagPair
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_89.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultihomogIdealEquivalenceStatement
import Definitions.hex_10.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RelevantPrimeOverMultihomogStatement
import Definitions.hex_89.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultihomogComponentQuotientStatement
import Definitions.hex_1d.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultihomogNonvanishingRatioStatement
import Definitions.hex_6c.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultihomogRatioInductionStatement
import Definitions.hex_3e.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultihomogCoveringFormsStatement
import Definitions.hex_d5.hex_14.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIsometricHermLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.twist_line : ∀ (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (P : Ideal (MvPolynomial (Σ k, ι k) ℤ)) (D : ℕ), IsArithVar P (D + 1) → ∀ (S : Finset Nat.Primes) (T : LocPair ι ℤ Unit), T.IsVertOff P S → ∀ A : HermLine ι, A.a = T.x () → IsSmoothHerm A → IsConjInvariantH A → ∃ A' : HermLine ι, IsSmoothHerm A' ∧ IsConjInvariantH A' ∧ T.IsIsometric P (fun _ => A) (fun _ => A') := by sorry
