-- Prove2me | Theorems.hex_e1.hex_b7.Thm_GlobalTheory_FinGL_RootExchange_mem_conj_iff
-- name    : GlobalTheory.FinGL.RootExchange.mem_conj_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:54.047594+00:00
-- url     : https://prove2.me/theorems/e1b7ef4f-0ea9-5788-b7f3-af6552297f61
-- title:
--   Root Exchange: mem conj iff
-- statement:
--   The Root Exchange construction uses the mem conj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L207-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L207-L237

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_91.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPositionCharMultiplicitySuccEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.RootExchange
open Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.FinGL.RootExchange.mem_conj_iff {ρ k : ℕ} (h : ρ + k < r) {g g' : GL (Fin r) F}
    (e : ∀ i j, (g' : Matrix (Fin r) (Fin r) F) i j = (g : Matrix (Fin r) (Fin r) F) (cyc ρ k h i) (cyc ρ k h j)) :
    g' ∈ unipSym F r ρ k ↔ g ∈ unip F r ∧ ∀ i j : Fin r, i.val = ρ → ρ < j.val → j.val ≤ ρ + k →
      (g : Matrix (Fin r) (Fin r) F) i j = 0 := by sorry
