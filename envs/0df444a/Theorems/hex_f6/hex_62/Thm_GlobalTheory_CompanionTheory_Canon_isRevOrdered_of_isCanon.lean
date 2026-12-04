-- Prove2me | Theorems.hex_f6.hex_62.Thm_GlobalTheory_CompanionTheory_Canon_isRevOrdered_of_isCanon
-- name    : GlobalTheory.CompanionTheory.Canon.isRevOrdered_of_isCanon
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:55:37.548036+00:00
-- url     : https://prove2.me/theorems/f662d868-3c34-5e67-a7b1-aff100a55ce2
-- title:
--   Canon: is Rev Ordered of is Canon
-- statement:
--   The Canon construction uses the is Rev Ordered of is Canon property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CanonicalSegmentsReverseOrdered.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CanonicalSegmentsReverseOrdered.lean#L10-L12

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_d8.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalSegmentsReverseOrdered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Canon

theorem GlobalTheory.CompanionTheory.Canon.isRevOrdered_of_isCanon {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {h : ℕ} (Γ : Fin h → Segment k) : IsCanon Γ → IsRevOrdered Γ := by sorry
