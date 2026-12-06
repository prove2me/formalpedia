-- Prove2me | Theorems.hex_f7.hex_99.Thm_GlobalTheory_ThK_Dbl_summable_decay
-- name    : GlobalTheory.ThK.Dbl.summable_decay
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:40:23.122865+00:00
-- url     : https://prove2.me/theorems/f799e6f4-a3b7-5eae-8b6f-b7c25864690c
-- title:
--   Dbl: summable decay
-- statement:
--   The Dbl construction uses the summable decay property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SliceSeminorm.lean#L95-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SliceSeminorm.lean#L95-L131

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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
open scoped TensorProduct NNReal Matrix SchwartzMap Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem GlobalTheory.ThK.Dbl.summable_decay (f : (κ → mixedEmbedding.mixedSpace F) → ℂ) (hf : ∀ N : ℕ, ∃ C : ℝ, ∀ z, ‖z‖ ^ N * ‖f z‖ ≤ C)
    {g : (κ → Af F) → ℂ} (hg : g ∈ SB (κ → Af F)) :
    Summable fun ξ : κ → F => pureA F f g (fun i => algebraMap F (AF F) (ξ i)) := by sorry
