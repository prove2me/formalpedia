-- Prove2me | Theorems.hex_f5.hex_92.Thm_PositivityTheory_UdReth2_piTensorProduct_map_surjective
-- name    : PositivityTheory.UdReth2.piTensorProduct_map_surjective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:43:32.55148+00:00
-- url     : https://prove2.me/theorems/f5921bfb-41db-5540-a39e-2398fa07caf9
-- title:
--   Ud Reth2: pi Tensor Product map surjective
-- statement:
--   The Ud Reth2 construction uses the pi Tensor Product map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/TemperedEigenvalueNorms/PiTensorProductMapSurjective.lean#L14-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/TemperedEigenvalueNorms/PiTensorProductMapSurjective.lean#L14-L27

import Mathlib
import Definitions.hex_09.hex_fe.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_AddOneLeOfPrecedes
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_46.hex_25.Def_BuildAid_D4
import Definitions.hex_b4.hex_e8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_PiTensorProductMapSurjective
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open PositivityTheory PositivityTheory.UdReth2

theorem PositivityTheory.UdReth2.piTensorProduct_map_surjective {α : Type} {Y Z : α → Type} [∀ a, AddCommGroup (Y a)]
    [∀ a, Module ℂ (Y a)] [∀ a, AddCommGroup (Z a)] [∀ a, Module ℂ (Z a)] (f : ∀ a, Y a →ₗ[ℂ] Z a)
    (hf : ∀ a, Function.Surjective (f a)) : Function.Surjective (PiTensorProduct.map f) := by sorry
