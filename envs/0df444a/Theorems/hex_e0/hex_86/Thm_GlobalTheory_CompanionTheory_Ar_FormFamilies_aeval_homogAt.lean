-- Prove2me | Theorems.hex_e0.hex_86.Thm_GlobalTheory_CompanionTheory_Ar_FormFamilies_aeval_homogAt
-- name    : GlobalTheory.CompanionTheory.Ar.FormFamilies.aeval_homogAt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:46:20.813254+00:00
-- url     : https://prove2.me/theorems/e0867691-8ac9-541d-8730-7bf2ed093885
-- title:
--   Form Families: aeval homog At
-- statement:
--   The Form Families construction uses the aeval homog At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordRelationsHomogeneous.lean#L132-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordRelationsHomogeneous.lean#L132-L147

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_fb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBoundStatement
import Definitions.hex_74.hex_2a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MatchStatement
import Definitions.hex_de.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordRelationsHomogeneous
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FormFamilies
open MvPolynomial
variable {σ : Type*}

theorem GlobalTheory.CompanionTheory.Ar.FormFamilies.aeval_homogAt {R : Type*} [Field R] (x : σ → R) (i : σ) (hi : x i ≠ 0)
    (G : MvPolynomial σ ℤ) :
    aeval x (homogAt i G) = x i ^ G.totalDegree * aeval (fun j => x j / x i) G := by sorry
