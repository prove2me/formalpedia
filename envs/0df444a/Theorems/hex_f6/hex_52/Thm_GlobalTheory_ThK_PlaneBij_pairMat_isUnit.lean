-- Prove2me | Theorems.hex_f6.hex_52.Thm_GlobalTheory_ThK_PlaneBij_pairMat_isUnit
-- name    : GlobalTheory.ThK.PlaneBij.pairMat_isUnit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:15:09.218897+00:00
-- url     : https://prove2.me/theorems/f652e94b-b333-573f-a47a-d51660b23dc0
-- title:
--   Plane Bij: pair Mat is Unit
-- statement:
--   The Plane Bij construction uses the pair Mat is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformBijective.lean#L178-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformBijective.lean#L178-L230

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_f4.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformBijective
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.PlaneBij
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.ThK.PlaneBij.pairMat_isUnit : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E)
    {n d n₁ d₁ r s r' s' i₀ i₁ j₀ j₁ : ℕ} (X : Spc F E n) (W : Spc F E d) (X₁ : Spc F E n₁) (W₁ : Spc F E d₁)
    (H : Plane E n n₁) (H' : Plane E d d₁), (∀ x, σ (σ x) = x) → X.IsHerm σ B r s → W.IsSkew σ B r' s' →
    H.IsAdapted σ B X X₁ j₀ j₁ → H'.IsAdapted σ B W W₁ i₀ i₁ → X.J.det ≠ 0 → W.J.det ≠ 0 →
    planeCoef H * planeMat H = 1 → planeMat H * planeCoef H = 1 →
    planeCoef H' * planeMat H' = 1 → planeMat H' * planeCoef H' = 1 →
    IsUnit (Matrix.of fun k m : Ic d₁ n₁ => planeGram σ X.J H (posS k).1 (posT m).1 * planeGram σ W.J H' (posS k).2 (posT m).2) := by sorry
