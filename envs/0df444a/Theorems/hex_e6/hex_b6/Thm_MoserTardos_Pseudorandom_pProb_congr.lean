-- Prove2me | Theorems.hex_e6.hex_b6.Thm_MoserTardos_Pseudorandom_pProb_congr
-- name    : MoserTardos.Pseudorandom.pProb_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:48:16.292985+00:00
-- url     : https://prove2.me/theorems/e6b63fa5-781c-4b69-8d07-6f514cb0769e
-- title:
--   Pseudorandom: p Prob congr
-- statement:
--   The Pseudorandom construction uses the p Prob congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L241-L243
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/PseudorandomLib/FiniteProb.lean#L241-L243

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

theorem MoserTardos.Pseudorandom.pProb_congr {S T : (ι → α) → Prop} (h : ∀ ω, S ω ↔ T ω) : pProb P S = pProb P T := by sorry

alias «Pseudorandom».«pProb_congr» := MoserTardos.Pseudorandom.pProb_congr
