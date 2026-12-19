-- Prove2me | Theorems.hex_e6.hex_63.Thm_GlobalTheory_ConeComm_cone_comm
-- name    : GlobalTheory.ConeComm.cone_comm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T11:54:00.67845+00:00
-- url     : https://prove2.me/theorems/e66333a7-d5cf-5bbf-a802-53499289994c
-- title:
--   Cone Comm: cone comm
-- statement:
--   The Cone Comm construction uses the cone comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingHaarEigenUnfolding.lean#L35-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingHaarEigenUnfolding.lean#L35-L100

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_93.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsLevi
import Definitions.hex_c6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingLeviTranslationIdentity
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserMeasureStatement
import Definitions.hex_56.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigurationStabiliserIntegralStatement
import Definitions.hex_c8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerEvalConfigFirstStatement
import Definitions.hex_77.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzEqOfIntegralsEqStatement
import Definitions.hex_c4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPreservesInnerProductStatement
import Definitions.hex_18.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingHaarEigenUnfolding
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
open GlobalTheory GlobalTheory.ConeComm

theorem GlobalTheory.ConeComm.cone_comm : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ (K : Subgroup (UA σ G.V.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ), IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ (h₁ : UA σ G₁.W.J), ∀ Ψ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')),
      om₁ (1, h₁) (cone B G.M om e K μK μ (shiftA H H') X.ν ((b + 2 - a') / 2) Ψ) =
        fun y => ∫ k, ∫ l, om₁ (1, h₁) (e (G.M.co.rho B.ψ (shiftA H H' l) (om (k.1, 1) Ψ))) y * (X.ν l : ℂ) *
          ((absE F E l : ℝ) : ℂ) ^ ((b + 2 - a') / 2) ∂μ ∂μK := by sorry
