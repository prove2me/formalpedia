-- Prove2me | Theorems.hex_fd.hex_76.Thm_GlobalTheory_CompanionTheory_ReorderRev_swap_lt_swap
-- name    : GlobalTheory.CompanionTheory.ReorderRev.swap_lt_swap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:56:13.676795+00:00
-- url     : https://prove2.me/theorems/fd76816e-c8e9-555b-a3a4-fe32bf47d1ae
-- title:
--   Reorder Rev: swap lt swap
-- statement:
--   The Reorder Rev construction uses the swap lt swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquiv.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquiv.lean#L19-L23

import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_91.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleAppendEquiv
import Definitions.hex_9f.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReverseOrderedProductPermEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ReorderRev
variable {α : Type*} {h : ℕ}

theorem GlobalTheory.CompanionTheory.ReorderRev.swap_lt_swap {i j x y : Fin h} (hij : (j : ℕ) = i + 1)
    (hxy : Equiv.swap i j x < Equiv.swap i j y) : x < y ∨ (x = j ∧ y = i) := by sorry
