-- Prove2me | Theorems.hex_e5.hex_11.Thm_MoserTardos_Pseudorandom_pProb_mono
-- name    : MoserTardos.Pseudorandom.pProb_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:05:27.982164+00:00
-- url     : https://prove2.me/theorems/e511ea23-4b0a-4013-9475-e50e78f0977b
-- title:
--   Pseudorandom: p Prob mono
-- statement:
--   The Pseudorandom construction uses the p Prob mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L132-L139
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L132-L139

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

theorem MoserTardos.Pseudorandom.pProb_mono (hP : IsPMF P) {S T : (ι → α) → Prop} (h : ∀ ω, S ω → T ω) :
    pProb P S ≤ pProb P T := by sorry

alias «Pseudorandom».«pProb_mono» := MoserTardos.Pseudorandom.pProb_mono
