-- Prove2me | Theorems.hex_f7.hex_7b.Thm_GlobalTheory_MixedForm_mixed_inv
-- name    : GlobalTheory.MixedForm.mixed_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:31:37.573668+00:00
-- url     : https://prove2.me/theorems/f77b7406-fcbf-5902-baa8-8864adf2c583
-- title:
--   Mixed Form: mixed inv
-- statement:
--   The Mixed Form construction uses the mixed inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearWeilFunctionalLocalUniqueness.lean#L130-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearWeilFunctionalLocalUniqueness.lean#L130-L162

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_53.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzRestrictFinitePlaceMemSchwartzBruh
import Definitions.hex_38.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMemOfMem
import Definitions.hex_c0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFormBox
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedProjectionPreservesSchwartzAdmStatement
import Definitions.hex_8e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartialEvaluationStatement
import Definitions.hex_01.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxProductDiagonalFunctionalNeZeroStatement
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslationInvariantFunctionalStatement
import Definitions.hex_50.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterNormOneUnitStatement
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DistribHaarCharSupportedIdeleEqLocalAbsValueStatement
import Definitions.hex_9a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormUnramifiedFactorizationStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_0f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGLEmbeddingUnitary
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_32.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalLocalUniqueness
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LatVac
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.MixedForm
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.MixedForm.mixed_inv (ψ : AddChar (AF F) ℂ) (v : Pl F) (φ₀ : (κ ⊕ κ → Fv F v) → ℂ) (hφ₀ : φ₀ ∈ SB (κ ⊕ κ → Fv F v))
    (l₁ l₂ : ((κ → Fv F v) → ℂ) →ₗ[ℂ] ℂ) (p₁ q₁ p₂ q₂ : κ → AF F)
    (hp : (1 - liftV v 1) • p₁ = (1 - liftV v 1) • p₂) (hq : (1 - liftV v 1) • q₁ = (1 - liftV v 1) • q₂)
    (h₁ : ∀ φ ∈ SB (κ → Fv F v), l₁ (schr (psiAt ψ v) (fun i => evFin F v (p₁ i), fun i => evFin F v (q₁ i)) φ) = l₁ φ)
    (h₂ : ∀ φ ∈ SB (κ → Fv F v), l₂ (schr (psiAt ψ v) (fun i => evFin F v (p₂ i), -fun i => evFin F v (q₂ i)) φ) = l₂ φ)
    (Φ : (κ ⊕ κ → AF F) → ℂ) (hΦ : Φ ∈ schA F (κ ⊕ κ)) :
    (GlobalTheory.DiagForm.lDiag F κ ∘ₗ proj v φ₀ (tensForm l₁ l₂)) (schr ψ (Sum.elim p₁ p₂, Sum.elim q₁ (-q₂)) Φ) =
      (GlobalTheory.DiagForm.lDiag F κ ∘ₗ proj v φ₀ (tensForm l₁ l₂)) Φ := by sorry
