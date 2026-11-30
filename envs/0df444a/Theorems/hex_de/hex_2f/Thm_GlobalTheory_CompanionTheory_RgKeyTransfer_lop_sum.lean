-- Prove2me | Theorems.hex_de.hex_2f.Thm_GlobalTheory_CompanionTheory_RgKeyTransfer_lop_sum
-- name    : GlobalTheory.CompanionTheory.RgKeyTransfer.lop_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:58:36.943932+00:00
-- url     : https://prove2.me/theorems/de2f327e-42c0-524c-b99b-292f3f566395
-- title:
--   Rg Key Transfer: lop sum
-- statement:
--   The Rg Key Transfer construction uses the lop sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L63-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TransferStatement.lean#L63-L72

import Mathlib
import Definitions.hex_b8.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_DiscreteSeries_DiscreteSeriesCovers_EquivariantSections_EquivSection
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_a1.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TransferStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix Topology
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKeyTransfer
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7 ReciprocityTheory.ChartRestriction.DS.Lap.LemK PositivityTheory.RgDs.K
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RgKeyTransfer.lop_sum {ι : Type*} (Y : Matrix (Fin n) (Fin n) ℂ) (s : Finset ι) (c : ι → ℂ)
    (F : ι → Matrix (Fin n) (Fin n) ℂ → ℂ) (hF : ∀ i, F i ∈ OmF n) :
    lop Y (∑ i ∈ s, c i • F i) = ∑ i ∈ s, c i • lop Y (F i) := by sorry
