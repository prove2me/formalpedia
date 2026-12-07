-- Prove2me | Theorems.hex_eb.hex_7c.Thm_GlobalTheory_ThK_Dbl_heckeL_ne_zero
-- name    : GlobalTheory.ThK.Dbl.heckeL_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:13:05.790467+00:00
-- url     : https://prove2.me/theorems/eb7c4d25-1114-5aa1-81f1-16551928a6df
-- title:
--   Dbl: hecke L ne zero
-- statement:
--   The Dbl construction uses the hecke L ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ExistsIsHeckeLOfCompleted.lean#L134-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/ExistsIsHeckeLOfCompleted.lean#L134-L160

import Mathlib
import Definitions.hex_91.hex_0a.Def_Development_WeilBound_ThetaLifts_LatticeBasics_GoodNe
import Definitions.hex_41.hex_80.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HeckeTateFunctionalEquationCM_b5d8ee93a05fae49
import Definitions.hex_f5.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCMTypeEmbedding_6f94135743cd969d
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLNeZeroNat
import Definitions.hex_f0.hex_8b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsIsHeckeLOfCompleted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.HeckeBridge GlobalTheory.IndefiniteRowSideFullHecke.CompletedLStripBounds
open GlobalTheory.CMVal (IsHeckeL IsCMType eulerFactor)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {I : Type} [Fintype I]

theorem GlobalTheory.ThK.Dbl.heckeL_ne_zero (hFE : GlobalTheory.Published.HeckeTateFunctionalEquation) [IsTotallyComplex E] {φ : I → E →+* ℂ} (hφ : IsCMType φ)
    {χ : Formalism.L2.Host.HChar E} {n : I → ℤ} (hu : χ.IsUnitary) (hn : χ.HasInf φ n) (h0 : ∃ i, n i ≠ 0) :
    ∃ L, IsHeckeL χ L ∧ ∀ z : ℤ, (∀ i, 0 < 2 * z + |n i|) → L z ≠ 0 := by sorry
