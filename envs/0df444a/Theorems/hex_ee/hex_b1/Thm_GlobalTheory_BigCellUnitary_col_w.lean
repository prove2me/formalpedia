-- Prove2me | Theorems.hex_ee.hex_b1.Thm_GlobalTheory_BigCellUnitary_col_w
-- name    : GlobalTheory.BigCellUnitary.col_w
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T04:01:07.203344+00:00
-- url     : https://prove2.me/theorems/eeb148d2-a13e-59dc-a3b3-7331d39b0929
-- title:
--   Big Cell Unitary: col w
-- statement:
--   The Big Cell Unitary construction uses the col w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BigCellMemUnitary.lean#L50-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/BigCellMemUnitary.lean#L50-L63

import Mathlib
import Definitions.hex_3e.hex_d0.Def_Formalism_FormalDegreeBessel_StatementBF
import Definitions.hex_ba.hex_11.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BigCellMemUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants
noncomputable section
open GlobalTheory
open GlobalTheory.BigCellUnitary

theorem GlobalTheory.BigCellUnitary.col_w (k r : ℕ) (c : Fin r → ℂ) (μ : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ)
    (i : Fin (2 * r + k + 1)) (b : Fin (k + 1)) :
    bigCell k r c μ i (wI k r b) =
      if hi : r ≤ i.val ∧ i.val ≤ r + k then μ ⟨i.val - r, by omega⟩ b else 0 := by sorry
