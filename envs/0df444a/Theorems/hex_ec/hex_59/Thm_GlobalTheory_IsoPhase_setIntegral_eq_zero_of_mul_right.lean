-- Prove2me | Theorems.hex_ec.hex_59.Thm_GlobalTheory_IsoPhase_setIntegral_eq_zero_of_mul_right
-- name    : GlobalTheory.IsoPhase.setIntegral_eq_zero_of_mul_right
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:52:27.032764+00:00
-- url     : https://prove2.me/theorems/ec59e1ea-6c2d-5a1b-98e6-c8199a8b49eb
-- title:
--   Iso Phase: set Integral eq zero of mul right
-- statement:
--   The Iso Phase construction uses the set Integral eq zero of mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralEqZeroOfMulRight.lean#L24-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralEqZeroOfMulRight.lean#L24-L74

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralEqZeroOfMulRight
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IsoPhase
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000

theorem GlobalTheory.IsoPhase.setIntegral_eq_zero_of_mul_right (σ : E →ₐ[F] E) {d d₁ : ℕ} (W : Spc F E d) (H' : Plane E d d₁)
    (μ : Measure (unip σ W H')) [hμ : μ.IsHaarMeasure] (𝓕 : Set (unip σ W H'))
    (h𝓕 : IsFundamentalDomain ((ratU σ W.J).subgroupOf (unip σ W H')) 𝓕 μ) (h1 : μ 𝓕 = 1)
    (f : unip σ W H' → ℂ) (hf : ∀ γ ∈ (ratU σ W.J).subgroupOf (unip σ W H'), ∀ x, f (γ * x) = f x)
    (g : unip σ W H') (t : ℂ) (ht : t ≠ 1) (hg : ∀ x, f (x * g) = t * f x) : ∫ x in 𝓕, f x ∂μ = 0 := by sorry
