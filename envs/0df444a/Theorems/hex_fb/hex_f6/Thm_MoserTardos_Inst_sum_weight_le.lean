-- Prove2me | Theorems.hex_fb.hex_f6.Thm_MoserTardos_Inst_sum_weight_le
-- name    : MoserTardos.Inst.sum_weight_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:37:05.029909+00:00
-- url     : https://prove2.me/theorems/fbf6d4ee-ba43-4832-8dbc-3c77884ecde6
-- title:
--   Inst: sum weight le
-- statement:
--   **The Galton–Watson bound.** Under the condition of the Lovász Local Lemma, the total weight
--   of the proper witness trees of any bounded depth rooted at `j` is at most `x j / (1 - x j)`.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/GaltonWatson.lean#L94-L132
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/GaltonWatson.lean#L94-L132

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

theorem MoserTardos.Inst.sum_weight_le {p x : Fin n → ℝ} (hp : ∀ j, 0 ≤ p j) (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, p j ≤ x j * ∏ k ∈ I.nbr j, (1 - x k)) :
    ∀ (d : ℕ) (j : Fin n), ∑ τ : I.Tr d j, I.weight p d j τ ≤ x j / (1 - x j)
  := by sorry
