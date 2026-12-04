-- Prove2me | Theorems.hex_f9.hex_0e.Thm_GlobalTheory_ThK_Dbl_sl_tensor
-- name    : GlobalTheory.ThK.Dbl.sl_tensor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:31:05.564238+00:00
-- url     : https://prove2.me/theorems/f90e8bcb-0bdd-5c7b-8e4f-aabc78aad6d1
-- title:
--   Dbl: sl tensor
-- statement:
--   The Dbl construction uses the sl tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SliceSeminorm.lean#L139-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LatticeBasics/SliceSeminorm.lean#L139-L145

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
import Definitions.hex_d9.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SliceSeminorm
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
open GroundTheory.Automorphic.GJMatrix GroundTheory.Global

theorem GlobalTheory.ThK.Dbl.sl_tensor (a : κ → AF F) (f : 𝓢(κ ⊕ κ → mixedEmbedding.mixedSpace F, ℂ)) (g : (κ ⊕ κ → Af F) → ℂ) :
    sl a (schwartzBruhatTensorPi f g) =
      schwartzBruhatTensorPi (slice (infPartPi a) f) fun u => g (Sum.elim (u + finPartPi a) u) := by sorry
