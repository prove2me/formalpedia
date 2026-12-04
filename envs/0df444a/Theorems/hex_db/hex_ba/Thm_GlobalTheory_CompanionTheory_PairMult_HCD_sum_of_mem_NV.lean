-- Prove2me | Theorems.hex_db.hex_ba.Thm_GlobalTheory_CompanionTheory_PairMult_HCD_sum_of_mem_NV
-- name    : GlobalTheory.CompanionTheory.PairMult.HCD.sum_of_mem_NV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:15:04.084113+00:00
-- url     : https://prove2.me/theorems/dbba27d7-e65f-5338-8c59-5e1fa72bc5de
-- title:
--   HCD: sum of mem NV
-- statement:
--   The HCD construction uses the sum of mem NV property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L132-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EvaluationGenerator.lean#L132-L157

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvaluationGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.HCD
open Formalism.REAL (GlRel)
open CompanionTheory.D.LK (Pos)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V] {lev : Fin n → ℕ}
  {E1 E2 : Fin n → Fin n → Module.End ℂ V}

theorem GlobalTheory.CompanionTheory.PairMult.HCD.sum_of_mem_NV {y : V} (hy : y ∈ NV lev E1 E2) :
    ∃ w : Lt n → V, y = ∑ l : Lt n, if inUL lev l then Tl E1 E2 l (w l) else 0 := by sorry
