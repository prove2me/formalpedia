-- Prove2me | Theorems.hex_eb.hex_4d.Thm_GlobalTheory_CompanionTheory_UnitFL_unit_fundamental_lemma_nonintegral
-- name    : GlobalTheory.CompanionTheory.UnitFL.unit_fundamental_lemma_nonintegral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:17:28.105665+00:00
-- url     : https://prove2.me/theorems/eb4d092b-0af6-4e23-b928-7c2661f8e839
-- title:
--   Unit FL: unit fundamental lemma nonintegral
-- statement:
--   The Unit FL construction uses the unit fundamental lemma nonintegral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L388-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitFundamentalLemmaFirstHolds.lean#L388-L406

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_6d.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitFundamentalLemmaFirstHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Polynomial PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitFL
noncomputable section
variable {k E : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra k E] [ValuativeExtension k E] [FiniteDimensional k E] [IsGalois k E]

theorem GlobalTheory.CompanionTheory.UnitFL.unit_fundamental_lemma_nonintegral (hD : D0a) (hL2 : L2) (hun : IsUnramifiedLoc k E) (σ : E ≃ₐ[k] E)
    (hgen : ∀ τ : E ≃ₐ[k] E, τ ∈ Subgroup.zpowers σ) {n : ℕ}
    [MeasurableSpace (GL (Fin n) E)] [MeasurableSpace (GL (Fin n) k)]
    (μE : Measure (GL (Fin n) E)) (μk : Measure (GL (Fin n) k))
    (δ : GL (Fin n) E) (γ : GL (Fin n) k) (h : GL (Fin n) E)
    (μδ : Measure (twCent (sigmaGL σ) δ)) (μγ : Measure (Subgroup.centralizer {γ}))
    (hN : normGL σ δ = h * incl γ * h⁻¹) (hγ : ¬ IsUnitIntegral γ) :
    twOrbIntegral (sigmaGL σ) μE δ μδ (unitFn E) = orbIntegral μk γ μγ (unitFn k) := by sorry
