-- Prove2me | Theorems.hex_fc.hex_28.Thm_GlobalTheory_JacGeom_exists_adapted
-- name    : GlobalTheory.JacGeom.exists_adapted
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:19:10.307039+00:00
-- url     : https://prove2.me/theorems/fc28f5d9-883a-511c-82c5-63aa8b0eee3d
-- title:
--   Jac Geom: exists adapted
-- statement:
--   The Jac Geom construction uses the exists adapted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBThetaDescentIdentity.lean#L270-L314
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBThetaDescentIdentity.lean#L270-L314

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsJacMapZero
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_09.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryMatrixSurjective
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_5d.hex_cf.Def_Development_AutomorphicArithmetic_LocalEmbeddings_OppLagr
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_55.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalFieldNormValuation
import Definitions.hex_64.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBThetaDescentIdentity
import Theorems.hex_c5.hex_57.Thm_GlobalTheory_Div_CoordOpp_incM_map_piW
import Theorems.hex_26.hex_ce.Thm_GlobalTheory_Div_CoordOpp_piW_cA
import Theorems.hex_3c.hex_9d.Thm_GlobalTheory_Div_CoordOpp_unit_map
import Theorems.hex_7c.hex_a8.Thm_GlobalTheory_FourSumComposition_piW_cA
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.JacGeom
open Matrix GlobalTheory.SplitGLLift GlobalTheory.KSplit
open GlobalTheory.Div.CoordOpp (piW_cA incM_map_piW unit_map)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {v : Pl F}
variable {B : Base F E} {d m r s r₁ s₁ i₀ i₁ : ℕ} {W : Spc F E d} {W₁ : Spc F E m} {H : Plane E d m}

theorem GlobalTheory.JacGeom.exists_adapted (hB : B.IsGood σ) (hW : W.IsSkew σ B r s) (hW₁ : W₁.IsSkew σ B r₁ s₁)
    (hA : H.IsAdapted σ B W W₁ i₀ i₁) (e : Fin 1 ⊕ Fin m ⊕ Fin 1 ≃ Fin d) (t : E →ₐ[F] Fv F v) :
    ∃ c : GL (Fin d) (Fv F v),
      (∀ (u : GL (Fin d) (Fv F v)) X Y, u.val.submatrix e e = fromBlocks 1 X 0 (fromBlocks 1 Y 0 1) →
        ∃ h ∈ UAt σ W (evFin F v), locMat t c h = u ∧ h ∈ unip σ W H) ∧
      ∀ (u : GL (Fin d) (Fv F v)) (x y : (Fv F v)ˣ) (g : GL (Fin m) (Fv F v)), u.val.submatrix e e =
          fromBlocks (of fun _ _ => (x : Fv F v)) 0 0 (fromBlocks g.val 0 0 (of fun _ _ => (y : Fv F v))) →
        ∃ h ∈ UAt σ W (evFin F v), locMat t c h = u ∧ ∃ h₁ ∈ UAt σ W₁ (evFin F v), locMat t 1 h₁ = g ∧
          IsLevi H (idl hB.cm t (x, y⁻¹)) h₁ h := by sorry
