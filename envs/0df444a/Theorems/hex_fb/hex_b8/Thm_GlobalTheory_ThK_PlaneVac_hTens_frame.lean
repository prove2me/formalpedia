-- Prove2me | Theorems.hex_fb.hex_b8.Thm_GlobalTheory_ThK_PlaneVac_hTens_frame
-- name    : GlobalTheory.ThK.PlaneVac.hTens_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:13:38.096894+00:00
-- url     : https://prove2.me/theorems/fbb89231-8a6d-5078-8dc8-d196d490a01e
-- title:
--   Plane Vac: h Tens frame
-- statement:
--   The Plane Vac construction uses the h Tens frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneDarbouxCoordinatesCompatible.lean#L43-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneDarbouxCoordinatesCompatible.lean#L43-L65

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
import Definitions.hex_ac.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchwartzNe
import Definitions.hex_a5.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneDarbouxCoordinatesCompatible
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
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
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneVac
open GlobalTheory.ThK.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.PlaneVac.hTens_frame {B : Base F E} {n d d₁ r' s' i₀ i₁ : ℕ} (X : Spc F E n) {W : Spc F E d} {W₁ : Spc F E d₁}
    {H : Plane E d d₁} (hB : B.IsGood σ) (hW : W.IsSkew σ B r' s') (hH : H.IsAdapted σ B W W₁ i₀ i₁)
    (w w' : Matrix (Fin n) (Fin d₁ ⊕ Fin 2) (AE F E)) :
    hTens (cA σ) (incM F X.J) (incM F W.J) (w * (incM F (frame H))ᵀ) (w' * (incM F (frame H))ᵀ) =
      -(∑ i, ∑ k, w i (.inr 1) * incM F X.J i k * cA σ (w' k (.inr 0))) +
        ∑ i, ∑ k, w i (.inr 0) * incM F X.J i k * cA σ (w' k (.inr 1)) +
        hTens (cA σ) (incM F X.J) (incM F W₁.J) (w.submatrix id .inl) (w'.submatrix id .inl) := by sorry
