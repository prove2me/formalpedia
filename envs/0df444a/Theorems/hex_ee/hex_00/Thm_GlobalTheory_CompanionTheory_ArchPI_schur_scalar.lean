-- Prove2me | Theorems.hex_ee.hex_00.Thm_GlobalTheory_CompanionTheory_ArchPI_schur_scalar
-- name    : GlobalTheory.CompanionTheory.ArchPI.schur_scalar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:21:36.93583+00:00
-- url     : https://prove2.me/theorems/ee005710-0038-515d-8e6b-0ffe154d1b7a
-- title:
--   Arch PI: schur scalar
-- statement:
--   The Arch PI construction uses the schur scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ArchimedeanPrincipalSeries.lean#L36-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ArchimedeanPrincipalSeries.lean#L36-L59

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_5f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignFrameUnitaryIso
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_42.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DenseKFiniteVectorsUnitaryGroupRep
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_d6.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ArchimedeanPrincipalSeries
import Theorems.hex_a1.hex_0e.Thm_Formalism_L2_DIV_schur_scalar
import Theorems.hex_8a.hex_8f.Thm_PI_CharIdemW_schur_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix NumberField
open scoped InnerProductSpace ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArchPI
open CompanionTheory.Rg.Fl CompanionTheory.D.gk.admitted
variable {K : Type} [Group K] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.CompanionTheory.ArchPI.schur_scalar (σ : K →* (H →L[ℂ] H)) (S : Submodule ℂ H) [FiniteDimensional ℂ S] (hS0 : S ≠ ⊥)
    (hS : ∀ k, ∀ x ∈ S, σ k x ∈ S)
    (hirr : ∀ T : Submodule ℂ H, T ≤ S → (∀ k, ∀ x ∈ T, σ k x ∈ T) → T = ⊥ ∨ T = S)
    (A : H →ₗ[ℂ] H) (hA : ∀ x ∈ S, A x ∈ S) (hc : ∀ k, ∀ x ∈ S, A (σ k x) = σ k (A x)) :
    ∃ c : ℂ, ∀ x ∈ S, A x = c • x := by sorry
