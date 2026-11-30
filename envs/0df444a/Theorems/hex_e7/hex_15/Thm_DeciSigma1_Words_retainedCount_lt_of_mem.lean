-- Prove2me | Theorems.hex_e7.hex_15.Thm_DeciSigma1_Words_retainedCount_lt_of_mem
-- name    : DeciSigma1.Words.retainedCount_lt_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T13:02:52.907796+00:00
-- url     : https://prove2.me/theorems/e715b329-9aad-4c77-be60-6c29af37236a
-- title:
--   Words: retained Count lt of mem
-- statement:
--   The Words construction uses the retained Count lt of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Words/Deletion.lean#L124-L129
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Words/Deletion.lean#L124-L129

module
public import Definitions.hex_7e.hex_a8.Def_LeanPool_DeciSigma1_Readers_Basic
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Order.Interval.Finset.Nat
public import Definitions.hex_02.hex_05.Def_LeanPool_DeciSigma1_Words_Deletion
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Words
open DeciSigma1.Readers
variable {α S : Type} {k : ℕ}
variable {D : Finset ℕ}

theorem DeciSigma1.Words.retainedCount_lt_of_mem {p a : ℕ} (hp : p ∈ D) (hpa : p < a) : retainedCount D a < a := by sorry
