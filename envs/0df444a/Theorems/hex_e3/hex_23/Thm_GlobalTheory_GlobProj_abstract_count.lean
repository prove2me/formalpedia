-- Prove2me | Theorems.hex_e3.hex_23.Thm_GlobalTheory_GlobProj_abstract_count
-- name    : GlobalTheory.GlobProj.abstract_count
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:50:36.804039+00:00
-- url     : https://prove2.me/theorems/e323c6b0-5961-5b40-a84d-6fe531e2e23e
-- title:
--   Glob Proj: abstract count
-- statement:
--   The Glob Proj construction uses the abstract count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalConvolutionOrthogonalProjectorProof.lean#L85-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalConvolutionOrthogonalProjectorProof.lean#L85-L150

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_6a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletedTensorDiscreteSeriesIrreducibleFormalDeStatement
import Definitions.hex_02.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIrrAndDenseOfIsFdegG
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjAbsHolds
import Definitions.hex_45.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralInvOfSupport
import Definitions.hex_ea.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalConvolutionOrthogonalProjectorProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GlobProj

theorem GlobalTheory.GlobProj.abstract_count {G H L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (σ : G → (H →L[ℂ] H)) (π : G → (L →L[ℂ] L)) (w : H)
    (hw : Dense (Submodule.span ℂ (Set.range fun g => σ g w) : Set H))
    (P E : L →L[ℂ] L) (hPP : ∀ y, P (P y) = P y) (hPs : ∀ x y : L, ⟪P x, y⟫_ℂ = ⟪x, P y⟫_ℂ)
    (hEE : ∀ y, E (E y) = E y) (hEs : ∀ x y : L, ⟪E x, y⟫_ℂ = ⟪x, E y⟫_ℂ)
    (hPE : ∀ y, P (E y) = E (P y)) (hc : ∀ g, E.comp (π g) = (π g).comp E)
    (hr : ∀ v, (∃ y, P y = v) ↔ ∃ io : H →L[ℂ] L, (∀ g : G, io ∘L σ g = π g ∘L io) ∧ v = io w)
    (S : Submodule ℂ (H →L[ℂ] L))
    (hS : ∀ A, A ∈ S ↔ ∃ A₀ : H →L[ℂ] L, (∀ g : G, A₀ ∘L σ g = π g ∘L A₀) ∧ E ∘L A₀ = A) :
    IsOrthProjOnto (P.comp E) (LinearMap.range ((P.comp E : L →L[ℂ] L) : L →ₗ[ℂ] L)) ∧
      (∀ A ∈ S, (P.comp E) (A w) = A w) ∧
      (∀ y, (P.comp E) y = y → ∃! A, A ∈ S ∧ A w = y) ∧
      Nonempty (S ≃ₗ[ℂ] LinearMap.range ((P.comp E : L →L[ℂ] L) : L →ₗ[ℂ] L)) := by sorry
