-- Prove2me | Theorems.hex_f5.hex_e1.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ExpLift_lift_of_local
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.lift_of_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:45:50.649429+00:00
-- url     : https://prove2.me/theorems/f5e17d9a-a538-5abf-bbcc-0f6799f3bc21
-- title:
--   Exp Lift: lift of local
-- statement:
--   The Exp Lift construction uses the lift of local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLinearLiftOfAdditiveFamily.lean#L112-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsLinearLiftOfAdditiveFamily.lean#L112-L174

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExpLift

theorem GlobalTheory.CompanionTheory.Ar.Flat.ExpLift.lift_of_local {A E F : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {P : A → Type*} [∀ b, Group (P b)]
    (ex : ∀ b, F → P b) (u : ∀ b, E → P b) (k : A × E → F) {W : Set A} (hW : IsOpen W) {r r₀ : ℝ}
    (hr : 0 < r) (hr₀ : 0 < r₀)
    (hex : ∀ b ∈ W, ∀ z w, ex b (z + w) = ex b z * ex b w)
    (hu : ∀ b ∈ W, ∀ z w, u b (z + w) = u b z * u b w)
    (hinj : ∀ b ∈ W, ∀ w ∈ ball (0 : F) r₀, ∀ w' ∈ ball (0 : F) r₀, ex b w = ex b w' → w = w')
    (hk : ∀ b ∈ W, ∀ z ∈ ball (0 : E) r,
      DifferentiableAt ℂ k (b, z) ∧ u b z = ex b (k (b, z)) ∧ k (b, z) ∈ ball (0 : F) (r₀ / 2)) :
    ∃ hl : A → (E →ₗ[ℂ] F), (∀ b ∈ W, ∀ z, ex b (hl b z) = u b z) ∧
      ∀ z, DifferentiableOn ℂ (fun b => hl b z) W := by sorry
