-- Prove2me | Theorems.hex_fe.hex_62.Thm_GlobalTheory_ShFam_CurvBound_eventually_abs_le
-- name    : GlobalTheory.ShFam.CurvBound.eventually_abs_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T17:19:38.799906+00:00
-- url     : https://prove2.me/theorems/fe622e1c-7a2b-5420-a9da-c8008382e408
-- title:
--   Curv Bound: eventually abs le
-- statement:
--   The Curv Bound construction uses the eventually abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DdcLogNormBoundedByKaehler.lean#L16-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DdcLogNormBoundedByKaehler.lean#L16-L49

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_ce.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DdcLogNormBoundedByKaehler
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open TopologicalSpace Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CurvBound
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.ShFam.CurvBound.eventually_abs_le {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {F G : X → E → ℝ} {x₀ : X} (hF : ∀ ξ, ContinuousAt (fun q : X × E => F q.1 q.2) (x₀, ξ))
    (hG : ∀ ξ, ContinuousAt (fun q : X × E => G q.1 q.2) (x₀, ξ))
    (sF : ∀ x (r : ℝ) ξ, F x (r • ξ) = r ^ 2 * F x ξ) (sG : ∀ x (r : ℝ) ξ, G x (r • ξ) = r ^ 2 * G x ξ)
    (hp : ∀ ξ, ξ ≠ 0 → 0 < G x₀ ξ) : ∃ K : ℝ, ∀ᶠ x in 𝓝 x₀, ∀ ξ, |F x ξ| ≤ K * G x ξ := by sorry
