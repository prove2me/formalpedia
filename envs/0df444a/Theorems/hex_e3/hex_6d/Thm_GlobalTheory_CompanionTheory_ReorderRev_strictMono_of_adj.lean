-- Prove2me | Theorems.hex_e3.hex_6d.Thm_GlobalTheory_CompanionTheory_ReorderRev_strictMono_of_adj
-- name    : GlobalTheory.CompanionTheory.ReorderRev.strictMono_of_adj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T18:56:04.027883+00:00
-- url     : https://prove2.me/theorems/e36dfcad-38e6-5700-8fb2-fe8b29cfe494
-- title:
--   Reorder Rev: strict Mono of adj
-- statement:
--   The Reorder Rev construction uses the strict Mono of adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquiv.lean#L25-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReverseOrderedProductPermEquiv.lean#L25-L38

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

theorem GlobalTheory.CompanionTheory.ReorderRev.strictMono_of_adj {g : Fin h → Fin h} (hg : ∀ p q : Fin h, (q : ℕ) = p + 1 → g p < g q) :
    StrictMono g := by sorry
