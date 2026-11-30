-- Prove2me | Theorems.hex_e7.hex_a5.Thm_DeciSigma1_Holes_Tail_mem_suffixDictionary
-- name    : DeciSigma1.Holes.Tail.mem_suffixDictionary
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:51:57.519801+00:00
-- url     : https://prove2.me/theorems/e7a5021f-3f55-423f-9412-65ba4cf160b0
-- title:
--   Tail: mem suffix Dictionary
-- statement:
--   The Tail construction uses the mem suffix Dictionary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Tail/Rays.lean#L213-L223
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Holes/Tail/Rays.lean#L213-L223

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_3d.hex_b9.Def_LeanPool_DeciSigma1_Arithmetic_DifferenceConstraints
public import Definitions.hex_9a.hex_96.Def_LeanPool_DeciSigma1_Words_Basic
public import Definitions.hex_bd.hex_8f.Def_LeanPool_DeciSigma1_Words_SuffixChains
public import Mathlib.Order.Nat
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.Ring.RingNF
public import Definitions.hex_61.hex_c9.Def_LeanPool_DeciSigma1_Holes_Tail_Rays
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Holes DeciSigma1.Holes.Tail
open DeciSigma1.Readers
open DeciSigma1.Words (pow)
open DeciSigma1.Readers.Table
variable {α S : Type} {k : ℕ}
variable [DecidableEq α]
variable {ts : List (List α)} {B : ℕ}

theorem DeciSigma1.Holes.Tail.mem_suffixDictionary {u : List α} :
    u ∈ suffixDictionary ts B ↔ u = [] ∨ ∃ t ∈ ts, u <:+: Words.suffixOfLength t B := by sorry
