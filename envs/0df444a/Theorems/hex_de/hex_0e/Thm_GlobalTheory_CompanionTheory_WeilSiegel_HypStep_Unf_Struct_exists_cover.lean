-- Prove2me | Theorems.hex_de.hex_0e.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Unf_Struct_exists_cover
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.exists_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T16:58:34.050106+00:00
-- url     : https://prove2.me/theorems/de0e3280-e219-5db3-af7d-6aff01467f1e
-- title:
--   Struct: exists cover
-- statement:
--   The Struct construction uses the exists cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabiliserSplittingAdelic.lean#L121-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabiliserSplittingAdelic.lean#L121-L162

import Mathlib
import Definitions.hex_8e.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ActWOneApply
import Definitions.hex_fe.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_HaarFundamentalDomainOrthogonalSum
import Definitions.hex_e2.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsetFinTwoEqCases
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleQuotientCompactRepresentatives
import Definitions.hex_b2.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabiliserSplittingAdelic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf
open GlobalTheory.CompanionTheory.SW.ThetaStage
variable {F E : Type} [Field F] [Field E] [Algebra F E] (R : Type) [CommRing R] [Algebra F R]
  [TopologicalSpace R] (σ : E →ₐ[F] E) {M : ℕ} (J : Matrix (Fin M) (Fin M) E)
variable {R σ J}

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Unf.Struct.exists_cover [CharZero E] [IsTopologicalRing (R ⊗[F] E)] [ContinuousSMul R (R ⊗[F] E)]
    (hσ : ∀ x, σ (σ x) = x) (hJ : ∀ i j, σ (J j i) = J i j) (h2 : Module.finrank F E = 2)
    {δ : E} (hδ : δ ≠ 0) (hσδ : σ δ = -δ) (hsc : Continuous (sigR R σ))
    {C : Set (R ⊗[F] E)} (hC : IsCompact C) (hCc : ∀ a, ∃ α : E, a - inclR R α ∈ C)
    {C₀ : Set R} (hC₀ : IsCompact C₀) (hC₀c : ∀ a, ∃ x : F, a - algebraMap F R x ∈ C₀) :
    ∃ K : Set (stabilizer₂ R σ J), IsCompact K ∧ ∀ m ∈ (piR R σ J).ker,
      ∃ γ ∈ ratP R σ J, piR R σ J γ = 1 ∧ γ * m ∈ K := by sorry
