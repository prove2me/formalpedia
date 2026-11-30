-- Prove2me | Theorems.hex_ff.hex_aa.Thm_GlobalTheory_CompanionTheory_LeibPhi_mem_mirabolicParabolic_iff_iotaM_mem
-- name    : GlobalTheory.CompanionTheory.LeibPhi.mem_mirabolicParabolic_iff_iotaM_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:34:44.620235+00:00
-- url     : https://prove2.me/theorems/ffaa5e11-f9ea-57ef-ae1d-8e33a2f7841b
-- title:
--   Leib Phi: mem mirabolic Parabolic iff iota M mem
-- statement:
--   The Leib Phi construction uses the mem mirabolic Parabolic iff iota M mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemParabolicIffMemEmbedded.lean#L31-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemParabolicIffMemEmbedded.lean#L31-L61

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_ef.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemParabolicIffMemEmbedded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi
open GlobalTheory.CompanionTheory.LeibPhi.IotaMem

theorem GlobalTheory.CompanionTheory.LeibPhi.mem_mirabolicParabolic_iff_iotaM_mem (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (m j : ℕ) (y : Mir k (m + j)) :
    y ∈ MirabolicParabolic k m j ↔ embedding₂ k (m + j) y ∈ MirabolicParabolic k m (j + 1) := by sorry
