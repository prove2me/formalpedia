-- Prove2me | Theorems.hex_e0.hex_59.Thm_GlobalTheory_CompanionTheory_Ar_AddBlock_exists_pow
-- name    : GlobalTheory.CompanionTheory.Ar.AddBlock.exists_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:31:43.071227+00:00
-- url     : https://prove2.me/theorems/e059ffa5-fc28-4c09-bb07-6df6c04c61d8
-- title:
--   Add Block: exists pow
-- statement:
--   The Add Block construction uses the exists pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsProductRefinement.lean#L108-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CoordsProductRefinement.lean#L108-L119

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_0b.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsProductRefinement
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.AddBlock
open TopologicalSpace Opposite
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
variable {ξ}

theorem GlobalTheory.CompanionTheory.Ar.AddBlock.exists_pow {U : X.Opens} (hgen : IsCptGen ξ) (hU : IsAffineOpen U) (hV : genPt ξ ∈ U)
    (hcl : ∀ q ∈ U, genPt ξ ⤳ q) (g : Γ(X, U)) (hg : genPt ξ ∈ X.basicOpen g) (a : Ω)
    (ha : ∀ p : Cpt ξ, p.1 ∈ X.basicOpen g → a ∈ regAt ξ p) :
    ∃ (N : ℕ) (f : Γ(X, U)), val ξ U hV g ^ N * a = val ξ U hV f := by sorry
