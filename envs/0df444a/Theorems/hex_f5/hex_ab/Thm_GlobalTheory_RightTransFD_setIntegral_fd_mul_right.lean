-- Prove2me | Theorems.hex_f5.hex_ab.Thm_GlobalTheory_RightTransFD_setIntegral_fd_mul_right
-- name    : GlobalTheory.RightTransFD.setIntegral_fd_mul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:31:35.221765+00:00
-- url     : https://prove2.me/theorems/f5ab8da1-2b25-5b27-97b9-e479093291ce
-- title:
--   Right Trans FD: set Integral fd mul right
-- statement:
--   The Right Trans FD construction uses the set Integral fd mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicIntegrableOnDomain.lean#L61-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicIntegrableOnDomain.lean#L61-L68

import Mathlib
import Definitions.hex_db.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldLP
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_79.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMulRightInvariantOfIsSkew
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_a8.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicIntegrableOnDomain
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.LiftPair
open scoped Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.RightTransFD
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.RightTransFD.setIntegral_fd_mul_right : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (m : ℕ) (JY : Matrix (Fin m) (Fin m) E), (∀ i j, σ (JY j i) = -JY i j) → JY.det ≠ 0 → ∀ (μ : Measure (UA σ JY)) (𝓕 : Set (UA σ JY)), μ.IsHaarMeasure → IsFundamentalDomain (ratU σ JY) 𝓕 μ → ∀ F₁ : UA σ JY → ℂ, (∀ γ ∈ ratU σ JY, ∀ h, F₁ (γ * h) = F₁ h) → ∀ x : UA σ JY, (IntegrableOn F₁ 𝓕 μ → IntegrableOn (fun h => F₁ (h * x)) 𝓕 μ) ∧ ∫ h in 𝓕, F₁ (h * x) ∂μ = ∫ h in 𝓕, F₁ h ∂μ := by sorry
