-- Prove2me | Theorems.hex_f8.hex_6c.Thm_GlobalTheory_IndLineGL_isSmooth_relJac_swap
-- name    : GlobalTheory.IndLineGL.isSmooth_relJac_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:06:14.647896+00:00
-- url     : https://prove2.me/theorems/f86c8aa4-3264-5b58-9e60-6a10bc70f0d6
-- title:
--   Ind Line GL: is Smooth rel Jac swap
-- statement:
--   The Ind Line GL construction uses the is Smooth rel Jac swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorDeterminantPairEquiv.lean#L216-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorDeterminantPairEquiv.lean#L216-L225

import Mathlib
import Definitions.hex_81.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlCastRfl
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_a0.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorDeterminantPairEquiv
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndLineGL
open GlobalTheory.SmGL GlobalTheory.PRep
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndLineGL.isSmooth_relJac_swap {α β : Type} [Fintype α] [Fintype β] [LinearOrder β]
    {mr : α → Type} [∀ i, Fintype (mr i)] [∀ i, DecidableEq (mr i)]
    {c : α → β → Type} [∀ i j, Fintype (c i j)] [∀ i j, DecidableEq (c i j)]
    {W : Type} [AddCommGroup W] [Module ℂ W] (f : ∀ i, (Σ j, c i j) ≃ mr i)
    {ρ : Representation ℂ (Levi k mr) W} (hρ : IsSmooth ρ) :
    IsSmooth ((relJac f ρ).comp (swapBlocks k c)) := by sorry
