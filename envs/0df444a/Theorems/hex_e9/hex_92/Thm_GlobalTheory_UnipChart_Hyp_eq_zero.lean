-- Prove2me | Theorems.hex_e9.hex_92.Thm_GlobalTheory_UnipChart_Hyp_eq_zero
-- name    : GlobalTheory.UnipChart.Hyp.eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:19:04.686323+00:00
-- url     : https://prove2.me/theorems/e992b836-3d12-54ad-a1c2-ef1be549b23f
-- title:
--   Hyp: eq zero
-- statement:
--   The Hyp construction uses the eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalCoordinateHomeomorph.lean#L309-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalCoordinateHomeomorph.lean#L309-L330

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_92.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemImLine
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_58.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCoordinatesInverse
import Definitions.hex_3a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHyperbolicPlaneRestrictedForm
import Definitions.hex_af.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalCoordinateHomeomorph
import Theorems.hex_da.hex_d7.Thm_Formalism_BranchingDeterminantCap_BsForm_eq_zero
import Theorems.hex_77.hex_d4.Thm_Formalism_L2_Col_IsFrameMod_eq_zero
import Theorems.hex_19.hex_e6.Thm_GlobalTheory_HasQExpansion_eq_zero
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_b9.hex_04.Thm_GlobalTheory_Published_SvN_Ops_eq_zero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.UnipChart
open GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.MatEq GlobalTheory.ThK.UnipDom.Inverse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {d b : ℕ} {J : Matrix (Fin d) (Fin d) E} {J₁ : Matrix (Fin b) (Fin b) E} {H : Plane E d b}

theorem GlobalTheory.UnipChart.Hyp.eq_zero (h : Hyp σ J J₁ H)
    (hspan : ∀ w : Fin d → E, ∃ (s t : E) (u : Fin b → E), w = s • H.x + H.ι *ᵥ u + t • H.y)
    (hdet : IsUnit J.det) (v : Fin d → AE F E) (h1 : fA σ J v (incV F H.x) = 0)
    (h2 : fA σ J v (incV F H.y) = 0) (h3 : ∀ z, fA σ J v (incM F H.ι *ᵥ z) = 0) : v = 0 := by sorry
