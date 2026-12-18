-- Prove2me | Theorems.hex_de.hex_63.Thm_GlobalTheory_TorusLamP_dblEv_props
-- name    : GlobalTheory.TorusLamP.dblEv_props
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:01:34.402108+00:00
-- url     : https://prove2.me/theorems/de6322d7-b163-5736-961b-eb2ae240844c
-- title:
--   Torus Lam P: dbl Ev props
-- statement:
--   The Torus Lam P construction uses the dbl Ev props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionLevi.lean#L24-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionLevi.lean#L24-L109

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipMat
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_90.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairThird
import Definitions.hex_9a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousGlueComp
import Definitions.hex_4b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSpaceDarbouxCharacterStatement
import Definitions.hex_67.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionIsPairStatement
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittCharacterConjugateInverseStatement
import Definitions.hex_ba.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicModulusNormEqAbsStatement
import Definitions.hex_30.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionLevi
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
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
open GlobalTheory GlobalTheory.TorusLamP
open GlobalTheory.DblEval

theorem GlobalTheory.TorusLamP.dblEv_props {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ) (hpair : IsPair B M χX χW om r s r' s')
    (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (M₁ : Model σ X W₁) (om₁ : Rep σ X W₁) (r₁ s₁ : ℕ)
    (hpair₁ : IsPair B M₁ χX χW om₁ r s r₁ s₁) (e : Fn F n d →ₗ[ℂ] Fn F n d₁) (he : IsEv B M M₁ 1 H'.ι (iso0 n H') e)
    (dd : Darboux (symp (R := AF F) (cA σ) (-1) (incM F X.J) (dbl (incM F W.J))) (Fin n × Fin d ⊕ Fin n × Fin d))
    (dd₁ : Darboux (symp (R := AF F) (cA σ) (-1) (incM F X.J) (dbl (incM F W₁.J))) (Fin n × Fin d₁ ⊕ Fin n × Fin d₁))
    (hdd : IsDblCoord (cA σ) (-1) (incM F X.J) (incM F W.J) M.co dd)
    (hdd₁ : IsDblCoord (cA σ) (-1) (incM F X.J) (incM F W₁.J) M₁.co dd₁) :
    (∀ Φ ∈ schA F (Fin n × Fin d ⊕ Fin n × Fin d),
        (partRₗ (conjLin e) ∘ₗ partLₗ e) Φ ∈ schA F (Fin n × Fin d₁ ⊕ Fin n × Fin d₁)) ∧
      (∀ (z : Matrix (Fin n) (Fin d₁ ⊕ Fin d₁) (AE F E)), ∀ Φ ∈ schA F (Fin n × Fin d ⊕ Fin n × Fin d),
        (partRₗ (conjLin e) ∘ₗ partLₗ e) (dd.rho B.ψ (z * (Matrix.fromBlocks (incM F H'.ι) 0 0 (incM F H'.ι))ᵀ) Φ) =
          dd₁.rho B.ψ z ((partRₗ (conjLin e) ∘ₗ partLₗ e) Φ)) ∧
      (∀ (y : Fin n → AE F E), ∀ Φ ∈ schA F (Fin n × Fin d ⊕ Fin n × Fin d),
        (partRₗ (conjLin e) ∘ₗ partLₗ e) (dd.rho B.ψ (Matrix.fromCols (Matrix.vecMulVec y (incV F H'.x)) 0) Φ) =
          (partRₗ (conjLin e) ∘ₗ partLₗ e) Φ ∧
        (partRₗ (conjLin e) ∘ₗ partLₗ e) (dd.rho B.ψ (Matrix.fromCols 0 (Matrix.vecMulVec y (incV F H'.x))) Φ) =
          (partRₗ (conjLin e) ∘ₗ partLₗ e) Φ) ∧
      (∀ l ∈ (adeleClass F).adm (Fin n × Fin d₁ ⊕ Fin n × Fin d₁),
        l ∘ₗ (partRₗ (conjLin e) ∘ₗ partLₗ e) ∈ (adeleClass F).adm (Fin n × Fin d ⊕ Fin n × Fin d)) ∧
      (∀ Φ₁ Φ₂ : Fn F n d, (partRₗ (conjLin e) ∘ₗ partLₗ e) (boxFun Φ₁ Φ₂) = boxFun (e Φ₁) (conjLin e Φ₂)) := by sorry
