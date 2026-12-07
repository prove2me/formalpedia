-- Prove2me | Theorems.hex_ed.hex_ad.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_foldr_lineDer_mul_right_e65378d9bbe7
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_foldr_lineDer_mul_right_e65378d9bbe7
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T17:02:14.611291+00:00
-- url     : https://prove2.me/theorems/edad983c-4056-5cac-b9e5-8995763aaf32
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl foldr line Der mul right e65378d9bbe7: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl foldr line Der mul
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl foldr line Der mul right e65378d9bbe7 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Transl foldr line Der mul right e65378d9bbe7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FrameFamilyRightTranslate.lean#L17-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FrameFamilyRightTranslate.lean#L17-L31

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_98.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmMulRightOfIsCMExt
import Definitions.hex_5b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightTranslateCommutesCenterAction
import Definitions.hex_7c.hex_05.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__FiniteDimensionalCoeffSpan_9d6393cb616e93e2
import Definitions.hex_08.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryActionAtRealPlace
import Definitions.hex_b8.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FrameFamilyRightTranslate
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Transl

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_foldr_lineDer_mul_right_e65378d9bbe7 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (b : GAd σ J) (l : List (ℝ → GAd σ J))
    (f : GAd σ J → ℂ) :
    l.foldr lineDer (fun x => f (x * b)) =
      fun x => (l.map fun γ t => b⁻¹ * γ t * b).foldr lineDer f (x * b) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Transl».«foldr_lineDer_mul_right» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Transl_foldr_lineDer_mul_right_e65378d9bbe7
