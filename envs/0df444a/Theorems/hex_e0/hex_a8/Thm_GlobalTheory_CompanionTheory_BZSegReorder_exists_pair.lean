-- Prove2me | Theorems.hex_e0.hex_a8.Thm_GlobalTheory_CompanionTheory_BZSegReorder_exists_pair
-- name    : GlobalTheory.CompanionTheory.BZSegReorder.exists_pair
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:43:00.47903+00:00
-- url     : https://prove2.me/theorems/e0a8e48b-5647-5882-8780-84213088078e
-- title:
--   BZSeg Reorder: exists pair
-- statement:
--   The BZSeg Reorder construction uses the exists pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwap.lean#L35-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ReorderOfUnlinkedCommuteSwap.lean#L35-L45

import Mathlib
import Definitions.hex_79.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_ProdIrrFiniteLength
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
import Definitions.hex_84.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ReorderOfUnlinkedCommuteSwap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZSegReorder
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZSegReorder.exists_pair {h : ℕ} (Δ : Fin h → Segment k) (hord : ∀ i j, i < j → ¬ (Δ i).Precedes (Δ j))
    (hlk : ∃ i j, (Δ i).Linked (Δ j)) :
    ∃ a b : Fin h, a < b ∧ (Δ b).Precedes (Δ a) ∧ ∀ c, a < c → c < b → ¬ (Δ c).Linked (Δ b) := by sorry
