-- Prove2me | Theorems.hex_eb.hex_f9.Thm_GlobalTheory_sum_weight_blockDiagonal_eq
-- name    : GlobalTheory.sum_weight_blockDiagonal_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T03:34:19.208589+00:00
-- url     : https://prove2.me/theorems/ebf9ca99-1ceb-5383-94ca-0d253e6498a9
-- title:
--   Global Theory: sum weight block Diagonal eq
-- statement:
--   The Global Theory construction uses the sum weight block Diagonal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GramBlockDiagonalEnergyBound.lean#L17-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GramBlockDiagonalEnergyBound.lean#L17-L35

import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_76.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GramBlockDiagonalEnergyBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Finset
open GlobalTheory

theorem GlobalTheory.sum_weight_blockDiagonal_eq {ι κ : Type} [Fintype ι] [DecidableEq κ] (B : ι → ι → ℂ)
    (k : ι → κ) (hB : ∀ i j, k i ≠ k j → B i j = 0) (f : κ → ℝ) :
    (∑ i, ∑ j, ((f (k i) : ℝ) : ℂ) * B i j).re =
      ∑ t ∈ Finset.univ.image k, f t *
        (∑ i ∈ Finset.univ.filter (fun i => k i = t),
          ∑ j ∈ Finset.univ.filter (fun j => k j = t), B i j).re := by sorry
