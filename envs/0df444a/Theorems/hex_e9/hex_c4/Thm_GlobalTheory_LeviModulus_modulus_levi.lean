-- Prove2me | Theorems.hex_e9.hex_c4.Thm_GlobalTheory_LeviModulus_modulus_levi
-- name    : GlobalTheory.LeviModulus.modulus_levi
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:45:00.215472+00:00
-- url     : https://prove2.me/theorems/e9c4cefb-56ab-5cc4-bbdf-ed0cc020159e
-- title:
--   Levi Modulus: modulus levi
-- statement:
--   The Levi Modulus construction uses the modulus levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAutomorphismMeasureScaling.lean#L68-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicAutomorphismMeasureScaling.lean#L68-L108

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddHaarLeftRightMulAdelicMatricesModule
import Definitions.hex_fb.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRestrictScalarsMatrixLeftRightMulAdeleTens
import Definitions.hex_33.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicAutomorphismMeasureScaling
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus

theorem GlobalTheory.LeviModulus.modulus_levi : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (b : ℕ) (J₁ : Matrix (Fin b) (Fin b) E), J₁.det ≠ 0 → ∀ (l : (AE F E)ˣ) (g₀ : UA σ J₁)
    [IsTopologicalAddGroup (Fin b → AE F E)] [LocallyCompactSpace (Fin b → AE F E)] [MeasurableSpace (Fin b → AE F E)]
    [BorelSpace (Fin b → AE F E)] (A : (Fin b → AE F E) ≃ₜ+ (Fin b → AE F E)),
    (∀ a, A a = l.1 • ((mat g₀⁻¹)ᵀ *ᵥ a)) → addEquivAddHaarChar A = absE F E l ^ b := by sorry
