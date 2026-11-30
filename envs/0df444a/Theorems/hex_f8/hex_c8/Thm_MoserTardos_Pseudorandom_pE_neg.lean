-- Prove2me | Theorems.hex_f8.hex_c8.Thm_MoserTardos_Pseudorandom_pE_neg
-- name    : MoserTardos.Pseudorandom.pE_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:04:05.69904+00:00
-- url     : https://prove2.me/theorems/f8c8b284-b61a-457d-bcf8-a28ac3915aae
-- title:
--   Pseudorandom: p E neg
-- statement:
--   The Pseudorandom construction uses the p E neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L72-L74
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L72-L74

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

theorem MoserTardos.Pseudorandom.pE_neg (f : (ι → α) → ℝ) : pE P (fun ω => -f ω) = -pE P f := by sorry

alias «Pseudorandom».«pE_neg» := MoserTardos.Pseudorandom.pE_neg
