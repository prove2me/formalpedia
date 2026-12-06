-- Prove2me | Theorems.hex_e5.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Fl_EigSubLat_LieEigenProjections_eigProj_eq_zero
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat.LieEigenProjections.eigProj_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:44:30.142135+00:00
-- url     : https://prove2.me/theorems/e5856c1a-2440-5010-8a56-07e8e2a8dd5a
-- title:
--   Lie Eigen Projections: eig Proj eq zero
-- statement:
--   The Lie Eigen Projections construction uses the eig Proj eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigenLocalBasisLogNorm.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/EigenLocalBasisLogNorm.lean#L31-L36

import Mathlib
import Definitions.hex_b9.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsTransition
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_0f.hex_79.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjSumSumEmbeddingsEqTrace
import Definitions.hex_60.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualBasisTraceLogNormStatement
import Definitions.hex_25.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenLocalBasisLogNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat
open GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat.LieEigenProjections
variable {E K U : Type} [Field E] [NumberField E] [Field K] [AddCommGroup U] [Module K U]

theorem GlobalTheory.CompanionTheory.Ar.Fl.EigSubLat.LieEigenProjections.eigProj_eq_zero (ρ : 𝓞 E →+* Module.End K U) (σ : E →+* K) (r : 𝓞 E) (s : K)
    (hs : s ≠ σ (r : E)) {u : U} (hu : ρ r u = s • u) : HT.eigProj ρ σ u = 0 := by sorry
