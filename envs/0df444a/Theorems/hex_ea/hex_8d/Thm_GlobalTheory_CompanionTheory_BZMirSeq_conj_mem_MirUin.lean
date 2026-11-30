-- Prove2me | Theorems.hex_ea.hex_8d.Thm_GlobalTheory_CompanionTheory_BZMirSeq_conj_mem_MirUin
-- name    : GlobalTheory.CompanionTheory.BZMirSeq.conj_mem_MirUin
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:44:04.618437+00:00
-- url     : https://prove2.me/theorems/ea8d28c8-05ef-5920-b2f5-031b0848db7b
-- title:
--   BZMir Seq: conj mem Mir Uin
-- statement:
--   The BZMir Seq construction uses the conj mem Mir Uin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIntertwinerOfEquiv.lean#L51-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsIntertwinerOfEquiv.lean#L51-L63

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_4a.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicFourierExpansion
import Definitions.hex_36.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGlLastRowEq
import Definitions.hex_8e.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicBetaSurjective
import Definitions.hex_33.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsIntertwinerOfEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirSeq
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZMirSeq.conj_mem_MirUin {n : ℕ} (h : Mir k n) (u : MirUin k n) : h * (u : Mir k n) * h⁻¹ ∈ MirUin k n := by sorry
