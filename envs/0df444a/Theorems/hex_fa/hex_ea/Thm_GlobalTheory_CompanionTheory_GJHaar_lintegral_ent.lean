-- Prove2me | Theorems.hex_fa.hex_ea.Thm_GlobalTheory_CompanionTheory_GJHaar_lintegral_ent
-- name    : GlobalTheory.CompanionTheory.GJHaar.lintegral_ent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:32:11.790674+00:00
-- url     : https://prove2.me/theorems/faeac731-cfc6-57c1-9c3b-8e01be24bd7d
-- title:
--   GJHaar: lintegral ent
-- statement:
--   The GJHaar construction uses the lintegral ent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L81-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GodementJacquetMinusOne.lean#L81-L90

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.GJHaar.lintegral_ent (ψ : AddChar F Circle) (E : (Fin 2 × Fin 2 → F) → ℝ≥0∞) (hE : Measurable E) :
    ∫⁻ X, E X ∂(Measure.pi fun _ : Fin 2 × Fin 2 => selfDualMeasure ψ) =
      ∫⁻ r₂, ∫⁻ b, ∫⁻ a, E (ent r₂ b a) ∂selfDualMeasure ψ ∂selfDualMeasure ψ ∂LFS.vol2 ψ := by sorry
