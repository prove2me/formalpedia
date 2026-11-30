-- Prove2me | Theorems.hex_e0.hex_4a.Thm_GlobalTheory_FlagFrame_gsFrame_col
-- name    : GlobalTheory.FlagFrame.gsFrame_col
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:00:16.994124+00:00
-- url     : https://prove2.me/theorems/e04a3c6f-2efb-5e14-945e-04ccf6b1c728
-- title:
--   Flag Frame: gs Frame col
-- statement:
--   The Flag Frame construction uses the gs Frame col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L152-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryFlagFrameExists.lean#L152-L157

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}

theorem GlobalTheory.FlagFrame.gsFrame_col (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (π : E → ι → ℂ)
    (A : E → Matrix (Fin n) (Fin n) ℂ) (y : E) (i : Fin n) :
    (fun a => gsFrame H π A y a i) =
      (((√(gradedGram (adaptedGram H π A y) i () ()).re)⁻¹ : ℝ) : ℂ) •
        (A y *ᵥ gsVec (adaptedGram H π A y) i) := by sorry
