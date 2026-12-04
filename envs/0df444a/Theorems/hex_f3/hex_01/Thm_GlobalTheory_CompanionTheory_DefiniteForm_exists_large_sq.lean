-- Prove2me | Theorems.hex_f3.hex_01.Thm_GlobalTheory_CompanionTheory_DefiniteForm_exists_large_sq
-- name    : GlobalTheory.CompanionTheory.DefiniteForm.exists_large_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:13:49.04133+00:00
-- url     : https://prove2.me/theorems/f30144ef-467b-5849-bfd5-d8cb4c71429a
-- title:
--   Definite Form: exists large sq
-- statement:
--   The Definite Form construction uses the exists large sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/DefinitenessStatement.lean#L29-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/DefinitenessStatement.lean#L29-L73

import Mathlib
import Definitions.hex_d3.hex_bd.Def_CompanionTheory_RealGroups_UnitaryAdmissibility_ArchimedeanUnitaryDual_StDefinite
import Definitions.hex_5c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalUnitaryGroupIsoConjIsometry
import Definitions.hex_8c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsOrthogonalBasisDotProductApplyEq
import Definitions.hex_b9.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmExtensionConjugationInvolutiveFixedField
import Definitions.hex_b8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSquareOfValuedSubOneLt
import Definitions.hex_a9.hex_2c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DefinitenessStatement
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
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DefiniteForm
open CompanionTheory.Rg.Fl

theorem GlobalTheory.CompanionTheory.DefiniteForm.exists_large_sq {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
    (a : Fin n → F) (ha : ∀ i, a i ≠ 0) (B : ℝ) :
    ∃ N : ℕ, B < N ∧ ∀ i, ∃ c : v.adicCompletion F,
      c * c * algebraMap F (v.adicCompletion F) (a i) = algebraMap F (v.adicCompletion F) (a i + N) := by sorry
