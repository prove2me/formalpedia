-- Prove2me | Theorems.hex_fb.hex_c3.Thm_MoserTardos_Pseudorandom_pProb_nonneg
-- name    : MoserTardos.Pseudorandom.pProb_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:04:07.796548+00:00
-- url     : https://prove2.me/theorems/fbc331a1-c342-5f0f-b489-6ad48b3fa6cb
-- title:
--   Pseudorandom: p Prob nonneg
-- statement:
--   The Pseudorandom construction uses the p Prob nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L121-L124
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L121-L124

module
public import Mathlib
public import Definitions.hex_b6.hex_61.Def_PseudorandomLib_FiniteProb
set_option autoImplicit true
@[expose] public section
public section
open Pseudorandom
open Finset
variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
variable {P : ι → α → ℝ}

theorem MoserTardos.Pseudorandom.pProb_nonneg (hP : IsPMF P) (S : (ι → α) → Prop) : 0 ≤ pProb P S := by sorry

alias «Pseudorandom».«pProb_nonneg» := MoserTardos.Pseudorandom.pProb_nonneg
