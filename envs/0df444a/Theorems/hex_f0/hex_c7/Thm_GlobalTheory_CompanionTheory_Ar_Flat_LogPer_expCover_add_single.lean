-- Prove2me | Theorems.hex_f0.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LogPer_expCover_add_single
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.LogPer.expCover_add_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:13:21.579673+00:00
-- url     : https://prove2.me/theorems/f0c7eb66-3780-5c88-8630-6c64b0e6a7d0
-- title:
--   Log Per: exp Cover add single
-- statement:
--   The Log Per construction uses the exp Cover add single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogPeriodsConjugateExists.lean#L27-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LogPeriodsConjugateExists.lean#L27-L36

import Mathlib
import Definitions.hex_b0.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DifferentiableOnStarStar
import Definitions.hex_53.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsConjugateLogPeriods
import Definitions.hex_72.hex_af.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LogPeriodsConjugateExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LogPer
open GroundTheory.Heights₂.Heights.Regular
variable {n a g : ℕ} {Λ : Type} [AddCommGroup Λ]

theorem GlobalTheory.CompanionTheory.Ar.Flat.LogPer.expCover_add_single (h : a ≤ n) (w : Fin n → ℂ) (i : Fin a) :
    expCover a (w + Pi.single (Fin.castLE h i) (2 * Real.pi * Complex.I)) = expCover a w := by sorry
