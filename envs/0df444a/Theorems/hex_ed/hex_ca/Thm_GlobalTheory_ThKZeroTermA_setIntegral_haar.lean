-- Prove2me | Theorems.hex_ed.hex_ca.Thm_GlobalTheory_ThKZeroTermA_setIntegral_haar
-- name    : GlobalTheory.ThKZeroTermA.setIntegral_haar
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:31:06.130485+00:00
-- url     : https://prove2.me/theorems/edca2743-1c53-54fb-a624-7598db4d9bb8
-- title:
--   Th KZero Term A: set Integral haar
-- statement:
--   The Th KZero Term A construction uses the set Integral haar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAExistsNonzeroConstant.lean#L63-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAExistsNonzeroConstant.lean#L63-L88

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1a.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneSecondVariableStatement
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_6d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAExistsNonzeroConstant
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
open GlobalTheory GlobalTheory.ThKZeroTermA
open scoped ENNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThKZeroTermA.setIntegral_haar (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (μ μ₁ : Measure (UA σ J))
    (hμ : μ.IsHaarMeasure) (hμ₁ : μ₁.IsHaarMeasure) :
    ∃ c : ℝ, 0 < c ∧ ∀ D D₁ : Set (UA σ J), IsFundamentalDomain (ratU σ J) D μ →
      IsFundamentalDomain (ratU σ J) D₁ μ₁ → ∀ f : UA σ J → ℂ, (∀ γ ∈ ratU σ J, ∀ g, f (γ * g) = f g) →
        ∫ g in D, f g ∂μ = (c : ℂ) * ∫ g in D₁, f g ∂μ₁ := by sorry
