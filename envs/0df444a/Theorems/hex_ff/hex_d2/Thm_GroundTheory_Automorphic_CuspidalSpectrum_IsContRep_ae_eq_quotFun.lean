-- Prove2me | Theorems.hex_ff.hex_d2.Thm_GroundTheory_Automorphic_CuspidalSpectrum_IsContRep_ae_eq_quotFun
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.IsContRep.ae_eq_quotFun
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:24:55.435482+00:00
-- url     : https://prove2.me/theorems/ffd23fd1-5b45-5776-9928-b389d5b859de
-- title:
--   Is Cont Rep: ae eq quot Fun
-- statement:
--   The Is Cont Rep construction uses the ae eq quot Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsContRep.lean#L93-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SummandsContRep.lean#L93-L102

import Mathlib
import Definitions.hex_e9.hex_10.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsBase
import Definitions.hex_90.hex_02.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_IsHilbertSchmidtOfAeEqDual
import Definitions.hex_61.hex_5d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SummandsContRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open scoped InnerProductSpace
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm RightCosetSpace Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => Reduction.rationalGLOne K n
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure]
variable {μ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.IsContRep.ae_eq_quotFun {φ : Lp ℂ 2 (quotientMeasure Γ₁ μ)} {F : normOneGL K n → ℂ}
    (h : IsContRep μ φ F) :
    (φ : RightCosetSpace Γ₁ → ℂ) =ᵐ[quotientMeasure Γ₁ μ] quotFun F h.2.1 := by sorry
