-- Prove2me | Theorems.hex_dd.hex_61.Thm_GlobalTheory_FinGL_RootExchange_mem_unipSym_iff
-- name    : GlobalTheory.FinGL.RootExchange.mem_unipSym_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:39:09.704857+00:00
-- url     : https://prove2.me/theorems/dd61ff7d-db06-4514-af12-ef6065def657
-- title:
--   Root Exchange: mem unip Sym iff
-- statement:
--   The Root Exchange construction uses the mem unip Sym iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L203-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricPositionCharMultiplicitySuccEq.lean#L203-L205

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

theorem GlobalTheory.FinGL.RootExchange.mem_unipSym_iff (ρ k : ℕ) (g : GL (Fin r) F) : g ∈ unipSym F r ρ k ↔
    g ∈ unip F r ∧ ∀ i j : Fin r, ρ ≤ i.val → i.val < ρ + k → j.val = ρ + k →
      (g : Matrix (Fin r) (Fin r) F) i j = 0 := by sorry
