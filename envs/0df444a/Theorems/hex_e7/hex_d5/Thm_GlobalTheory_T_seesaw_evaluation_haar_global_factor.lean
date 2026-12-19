-- Prove2me | Theorems.hex_e7.hex_d5.Thm_GlobalTheory_T_seesaw_evaluation_haar_global_factor
-- name    : GlobalTheory.T.seesaw_evaluation_haar_global_factor
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T12:29:46.08118+00:00
-- url     : https://prove2.me/theorems/e7d59852-af8d-55a7-a2eb-3b2615c36923
-- title:
--   T: seesaw evaluation haar global factor
-- statement:
--   The T construction uses the seesaw evaluation haar global factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawEvaluationHaarGlobalFactor.lean#L470-L626
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawEvaluationHaarGlobalFactor.lean#L470-L626

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_e3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatFixLeRatStab
import Definitions.hex_8e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaBasicPropertiesStatement
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviTorusEvaluationStatement
import Definitions.hex_6c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEigenIntertwinerTripleCompatible
import Definitions.hex_af.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinateHomeomorph
import Definitions.hex_46.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensEqZero
import Definitions.hex_dd.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HTensVmvLeft
import Definitions.hex_fc.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParabolicLeviUnipotentSplit
import Definitions.hex_e9.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLeviClosureMem
import Definitions.hex_73.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarFundamentalDomainParabolicIntegral
import Definitions.hex_22.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeviLiftOfAdaptedPlane
import Definitions.hex_85.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCountable
import Definitions.hex_76.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesMeasurable
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_2c.hex_76.Def_Development_AutomorphicArithmetic_DivisorFrames_SkewWittCompactDecomposition
import Definitions.hex_4c.hex_47.Def_Development_AutomorphicArithmetic_DivisorFrames_UnipotentRationalHeightBound
import Definitions.hex_30.hex_78.Def_Development_AutomorphicArithmetic_DivisorFrames_CompactIntegralVectorHeight
import Definitions.hex_8c.hex_55.Def_Development_AutomorphicArithmetic_DivisorFrames_IntegralVectorsHeightSummable
import Definitions.hex_39.hex_68.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalThetaGeometryTriple
import Definitions.hex_57.hex_6d.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaGeometryTripleIntegral
import Definitions.hex_6f.hex_b7.Def_Development_AutomorphicArithmetic_DivisorFrames_SymplecticDualDecayBound
import Definitions.hex_c2.hex_3b.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaGeometryTripleSchwartz
import Definitions.hex_7f.hex_49.Def_Development_AutomorphicArithmetic_DivisorFrames_ThetaSchwartzBruhatBound
import Definitions.hex_b2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSpaceStatement
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
import Definitions.hex_10.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenIntegralHaar
import Definitions.hex_c6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTriple
import Definitions.hex_c2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeftInvariantDual
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_d2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawEvaluationHaarGlobalFactor
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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
open GlobalTheory.ConeSmallUnf
noncomputable section
open UpperTheory.Dv.ConeEst

theorem GlobalTheory.T.seesaw_evaluation_haar_global_factor : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a b : ℕ)
    (G : Geo σ a (b + 2)) (G₁ : Geo σ a b) (H : Plane E (b + 2) b) (H' : Plane E (a + (b + 2)) (a + b)), CfgB B G G₁ H H' →
    ∀ e', IsEv B G.M' G₁.M' H.ι H'.ι (isoB H H') e' → ∀ (K : Subgroup (UA σ G.V'.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ),
    IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure → ∀ γ, IsWitt (σ := σ) (J := G.W.J) H'.x γ →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ Φ' ∈ PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁,
    ∀ hf : UA σ G.V'.J → ℝ, GlobalTheory.ConeSmall.IsIwaHt K H.x hf → (∀ g, ∃ (p k : UA σ G.V'.J) (l : (AE F E)ˣ), k ∈ K ∧ mat p *ᵥ incV F H.x = l.1 • incV F H.x ∧ g = p * k) →
    ∃ s₁ : ℝ, ∀ r : ℝ, s₁ < r → ∀ S : Set (UA σ G.W.J), IsCompact S → ∃ A : IsoV σ G.W.J → ENNReal,
    (∀ R : Set (IsoV σ G.W.J), GlobalTheory.ConeSmallClaim.NonProp R → ∑' w : R, A w ≠ ⊤) ∧
    ∀ 𝓓₁ : Set (UA σ G.V'.J), IsFundamentalDomain (GlobalTheory.ConeSmallClaim.ratFix σ G.V'.J H.x) 𝓓₁ G.M'.μ → ∀ w, ∀ h ∈ S,
      ∫⁻ g in 𝓓₁, ENNReal.ofReal (‖termW B G.M' H H' e' om' Φ' γ w g h‖ * hf g ^ (r + (((b + 2 : ℕ) : ℝ) - 1) / 2)) ∂G.M'.μ ≤ A w := by sorry
