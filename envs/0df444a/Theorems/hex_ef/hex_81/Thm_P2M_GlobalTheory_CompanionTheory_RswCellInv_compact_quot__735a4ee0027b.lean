-- Prove2me | Theorems.hex_ef.hex_81.Thm_P2M_GlobalTheory_CompanionTheory_RswCellInv_compact_quot__735a4ee0027b
-- name    : P2M_GlobalTheory_CompanionTheory_RswCellInv_compact_quot__735a4ee0027b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:32.515133+00:00
-- url     : https://prove2.me/theorems/ef818f23-3f27-5e92-9559-3504ac1bfd65
-- title:
--   P2 M Global Theory Companion Theory Rsw Cell Inv compact quot  735a4ee0027b: P2 M Global Theory Companion Theory Rsw Cell Inv compact quot  735a4ee0027b
-- statement:
--   The P2 M Global Theory Companion Theory Rsw Cell Inv compact quot  735a4ee0027b construction uses the P2 M Global Theory Companion Theory Rsw Cell Inv compact quot  735a4ee0027b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSmulQuot.lean#L88-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSmulQuot.lean#L88-L102

import Mathlib
import Definitions.hex_16.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellAbs
import Definitions.hex_0c.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSmulQuot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswCellInv
open PositivityTheory.Rg.Rsw.Cell
variable {G : Type} [Group G] [TopologicalSpace G]
variable [IsTopologicalGroup G]

theorem P2M_GlobalTheory_CompanionTheory_RswCellInv_compact_quot__735a4ee0027b {P : Subgroup G}
    (hco : ∃ C : Set G, IsCompact C ∧ ∀ g, ∃ q ∈ P, ∃ c ∈ C, g = q * c) : CompactSpace (G ⧸ P) := by sorry

alias «GlobalTheory».«CompanionTheory».«RswCellInv».«compact_quot'» := P2M_GlobalTheory_CompanionTheory_RswCellInv_compact_quot__735a4ee0027b
