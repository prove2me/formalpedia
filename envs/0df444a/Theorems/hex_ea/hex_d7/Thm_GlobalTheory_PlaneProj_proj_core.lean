-- Prove2me | Theorems.hex_ea.hex_d7.Thm_GlobalTheory_PlaneProj_proj_core
-- name    : GlobalTheory.PlaneProj.proj_core
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T00:53:43.673706+00:00
-- url     : https://prove2.me/theorems/ead77582-1a96-589c-84b1-02c7a047bf82
-- title:
--   Plane Proj: proj core
-- statement:
--   The Plane Proj construction uses the proj core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerLeviDecomposition.lean#L30-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerLeviDecomposition.lean#L30-L84

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
import Definitions.hex_39.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerLeviDecomposition
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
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
open GlobalTheory GlobalTheory.PlaneProj
open Matrix
variable {A : Type} [CommRing A] {m n k : Type} [Fintype m] [Fintype n] [Fintype k]

theorem GlobalTheory.PlaneProj.proj_core {d d₁ : Type} [Fintype d] [Fintype d₁] [DecidableEq d] [DecidableEq d₁] (c : A →+* A)
    (P J : Matrix d d A) (J₁ : Matrix d₁ d₁ A) (ι : Matrix d d₁ A) (π : Matrix d₁ d A) (x y : d → A)
    (hP : Pᵀ * J * P.map c = J) (hPx : P *ᵥ x = x)
    (hframe : vecMulVec x (J *ᵥ (c ∘ y)) + ι * π - vecMulVec y (J *ᵥ (c ∘ x)) = 1)
    (hgram : ιᵀ * J * ι.map c = J₁) (hιx : (ιᵀ * J) *ᵥ (c ∘ x) = 0) (hxι : x ᵥ* (J * ι.map c) = 0)
    (hxx : x ⬝ᵥ (J *ᵥ (c ∘ x)) = 0) (hJ₁ : IsUnit J₁.det) :
    (π * P * ι)ᵀ * J₁ * (π * P * ι).map c = J₁ ∧ IsUnit (π * P * ι).det ∧
      ∀ z, P *ᵥ (ι *ᵥ z) = ι *ᵥ ((π * P * ι) *ᵥ z) + ((J *ᵥ (c ∘ y)) ⬝ᵥ (P *ᵥ (ι *ᵥ z))) • x := by sorry
