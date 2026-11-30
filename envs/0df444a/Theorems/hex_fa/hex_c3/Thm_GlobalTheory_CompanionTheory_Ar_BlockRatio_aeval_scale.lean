-- Prove2me | Theorems.hex_fa.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_BlockRatio_aeval_scale
-- name    : GlobalTheory.CompanionTheory.Ar.BlockRatio.aeval_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:06:27.962129+00:00
-- url     : https://prove2.me/theorems/fac3b26d-6ccb-5e50-91c1-6385aa7cbb58
-- title:
--   Block Ratio: aeval scale
-- statement:
--   The Block Ratio construction uses the aeval scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmallPointsCoordRatioBound.lean#L17-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmallPointsCoordRatioBound.lean#L17-L26

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_00.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BlockRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {σ : Type} [Fintype σ]

theorem GlobalTheory.CompanionTheory.Ar.BlockRatio.aeval_scale {R : Type} [CommRing R] {F : MvPolynomial σ ℤ} {n : ℕ} (hF : F.IsHomogeneous n) (c : R)
    (x : σ → R) : MvPolynomial.aeval (fun j => c * x j) F = c ^ n * MvPolynomial.aeval x F := by sorry
