-- Prove2me | Theorems.hex_eb.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_BZPhiPG_DConj_blockIndex_true_eq_natAdd__03c54c9e9b97
-- name    : P2M_GlobalTheory_CompanionTheory_BZPhiPG_DConj_blockIndex_true_eq_natAdd__03c54c9e9b97
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:12:59.740974+00:00
-- url     : https://prove2.me/theorems/eb6de5ae-908a-5912-bc2b-a3546d210868
-- title:
--   P2 M Global Theory Companion Theory BZPhi PG DConj block Index true eq nat Add  03c54c9e9b97: P2 M Global Theory Companion Theory BZPhi PG DConj block Index true eq nat Add  03c54c9e9b97
-- statement:
--   The P2 M Global Theory Companion Theory BZPhi PG DConj block Index true eq nat Add  03c54c9e9b97 construction uses the P2 M Global Theory Companion Theory BZPhi PG DConj block Index true eq nat Add  03c54c9e9b97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentCommuteShiftedEmbedding.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentCommuteShiftedEmbedding.lean#L25-L27

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_ee.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecomposition
import Definitions.hex_34.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GpProjUnipotentSurjective
import Definitions.hex_16.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDichotomy
import Definitions.hex_0f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentCommuteShiftedEmbedding
import Theorems.hex_95.hex_79.Thm_GlobalTheory_CompanionTheory_BZMir_GpExists_unip_apply_last_last
import Theorems.hex_3f.hex_46.Thm_GlobalTheory_CompanionTheory_BZMir_GpExists_unip_apply_of_ne_last

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.DConj
open GlobalTheory.CompanionTheory.BZPhiPG.Cells GlobalTheory.CompanionTheory.LeibPhi GlobalTheory.CompanionTheory.BZPhiPhi
open GlobalTheory.CompanionTheory.BZMir.GpExists (unip_apply_of_ne_last unip_apply_last_last)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_BZPhiPG_DConj_blockIndex_true_eq_natAdd__03c54c9e9b97 (i t : ℕ) (b : Fin (t + 1)) :
    eGP (i + 1) t ⟨true, b⟩ = (Fin.natAdd (i + 1) b : Fin ((i + 1) + (t + 1))) := by sorry

alias «GlobalTheory».«CompanionTheory».«BZPhiPG».«DConj».«blockIndex_true_eq_natAdd₂» := P2M_GlobalTheory_CompanionTheory_BZPhiPG_DConj_blockIndex_true_eq_natAdd__03c54c9e9b97
