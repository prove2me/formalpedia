-- Prove2me | Theorems.hex_de.hex_67.Thm_GlobalTheory_CompanionTheory_SW_GBall_local_quadratic_density_bound_at_level
-- name    : GlobalTheory.CompanionTheory.SW.GBall.local_quadratic_density_bound_at_level
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:12:27.103781+00:00
-- url     : https://prove2.me/theorems/de67fd8b-1f94-5ec5-9f95-826fcfca3d08
-- title:
--   GBall: local quadratic density bound at level
-- statement:
--   The GBall construction uses the local quadratic density bound at level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/LocalQuadraticDensityBoundNonzero.lean#L285-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/LocalQuadraticDensityBoundNonzero.lean#L285-L442

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_16.hex_2f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityNearOneStatement
import Definitions.hex_d5.hex_a4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardLocalHaarPropertiesStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_75.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalQuadraticDensityBoundNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.GBall
variable {F : Type} [Field F] [NumberField F]
variable {v : HeightOneSpectrum (𝓞 F)} {ι : Type} [Fintype ι]

theorem GlobalTheory.CompanionTheory.SW.GBall.local_quadratic_density_bound_at_level {lam : Measure (Fv F v)} (hstd : IsStdV v lam) (h2 : Valued.v (2 : Fv F v) = 1)
    [DecidableEq ι] (B : Matrix ι ι (Fv F v)) (hsym : B.IsSymm)
    (hB : ∀ i j, B i j ∈ v.adicCompletionIntegers F) (hdet : Valued.v B.det = 1)
    (M : ℕ) (hc : Fintype.card ι = 2 * M) (hM : 3 ≤ M) (n : ℕ) :
    ∀ s : Fv F v, s ∈ v.adicCompletionIntegers F → s ≠ 0 → WithZero.exp (-(n : ℤ)) ≤ Valued.v s →
      ∃ D : ℝ≥0, |(D : ℝ) - 1| ≤ 2 / (Ideal.absNorm v.asIdeal : ℝ) ^ (M - 1) ∧
        ∀ A : Set (Fv F v), MeasurableSet A → A ⊆ {z | Valued.v (z - s) < Valued.v s} →
          (Measure.pi fun _ : ι => lam) {x | (∀ i, x i ∈ v.adicCompletionIntegers F) ∧
            (2 : Fv F v)⁻¹ * (x ⬝ᵥ (B *ᵥ x)) ∈ A} = (D : ℝ≥0∞) * lam A := by sorry
