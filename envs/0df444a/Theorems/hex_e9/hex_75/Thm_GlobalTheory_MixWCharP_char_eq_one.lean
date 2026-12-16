-- Prove2me | Theorems.hex_e9.hex_75.Thm_GlobalTheory_MixWCharP_char_eq_one
-- name    : GlobalTheory.MixWCharP.char_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:26:56.777485+00:00
-- url     : https://prove2.me/theorems/e9750b86-4435-5f1b-b240-8c69421e0288
-- title:
--   Mix WChar P: char eq one
-- statement:
--   The Mix WChar P construction uses the char eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionAdaptedPlane.lean#L358-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionAdaptedPlane.lean#L358-L406

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_1f.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryCharacterTrivialOfSiegelStatement
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_ec.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestriction
import Definitions.hex_f2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorProductSchwartzAdelic
import Definitions.hex_02.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPairTransfer
import Definitions.hex_56.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneRestrictionPairFourth
import Definitions.hex_8b.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictToSubspaceLeft
import Definitions.hex_74.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromColsMulBlockDiagTranspose
import Definitions.hex_cd.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictToSubspaceRight
import Definitions.hex_c1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledDarbouxCoordsCompatStatement
import Definitions.hex_19.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryBlockConjugateStatement
import Definitions.hex_18.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionAdaptedPlane
import Theorems.hex_00.hex_6c.Thm_GlobalTheory_DblCompare_extL
import Theorems.hex_82.hex_ab.Thm_GlobalTheory_DblCompare_fromCols_vecMulVec_zero
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_DblCompare_fromCols_zero_vecMulVec
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_DblCompare_proj_mem_adm
import Theorems.hex_46.hex_5e.Thm_GlobalTheory_DblCompare_vecMulVec_mul_transpose
import Theorems.hex_e6.hex_68.Thm_GlobalTheory_MixWChar_boxFun_ne_zero
import Theorems.hex_af.hex_b7.Thm_GlobalTheory_MixWChar_char_eq_one
import Theorems.hex_97.hex_56.Thm_GlobalTheory_MixWChar_eq_one_of_boxFun
import Theorems.hex_8f.hex_7b.Thm_GlobalTheory_MixWChar_exists_dbl_left
import Theorems.hex_8b.hex_f0.Thm_GlobalTheory_UnitaryCharacter_char_eq_one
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
open GlobalTheory GlobalTheory.MixWCharP
open GlobalTheory.DblCompare (extL proj_mem_adm vecMulVec_mul_transpose fromCols_vecMulVec_zero fromCols_zero_vecMulVec)
open GlobalTheory.MixWChar (exists_dbl_left boxFun_ne_zero eq_one_of_boxFun)

theorem GlobalTheory.MixWCharP.char_eq_one : GlobalTheory.FunPr.Hypotheses₂ → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
    (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (i₀ i₁ : ℕ) (M₁ : Model σ X W₁) (om₁ : Rep σ X W₁) (r₁ s₁ : ℕ),
      H'.IsAdapted σ B W W₁ i₀ i₁ → IsPair B M₁ χX χW om₁ r s r₁ s₁ → ∀ e, IsEv B M M₁ 1 H'.ι (iso0 n H') e →
      ∀ c : UA σ W₁.J →* ℂˣ, Continuous c →
      (∀ h₁ m, IsLevi H' 1 h₁ m → ∀ Φ ∈ schA F (Fin n × Fin d), e (om (1, m) Φ) = (c h₁ : ℂ) • om₁ (1, h₁) (e Φ)) → c = 1 := by sorry
