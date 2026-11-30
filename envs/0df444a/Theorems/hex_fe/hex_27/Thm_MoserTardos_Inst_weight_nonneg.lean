-- Prove2me | Theorems.hex_fe.hex_27.Thm_MoserTardos_Inst_weight_nonneg
-- name    : MoserTardos.Inst.weight_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:37:24.516147+00:00
-- url     : https://prove2.me/theorems/fe27988e-80df-420c-b41f-8c3bfd635733
-- title:
--   Inst: weight nonneg
-- statement:
--   The Inst construction uses the weight nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/GaltonWatson.lean#L77-L87
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/GaltonWatson.lean#L77-L87

module
public import Definitions.hex_89.hex_2c.Def_MoserTardos_Defs
public import Definitions.hex_aa.hex_d4.Def_MoserTardos_GaltonWatson
set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)

theorem MoserTardos.Inst.weight_nonneg {p : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) :
    ∀ (d : ℕ) (j : Fin n) (τ : I.Tr d j), 0 ≤ I.weight p d j τ
  := by sorry
