-- Prove2me | Theorems.hex_fd.hex_e6.Thm_MoserTardosTheorem_pProb_running_le
-- name    : MoserTardosTheorem.pProb_running_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:40.863573+00:00
-- url     : https://prove2.me/theorems/fde6b165-f8a9-4e3c-8b93-8b69a8a73f4c
-- title:
--   Moser Tardos Theorem: p Prob running le
-- statement:
--   The probability that the algorithm has not stopped after `t` steps is at most
--   `(∑ j, x j / (1 - x j)) / t`.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L200-L207
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L200-L207

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
public import Theorems.hex_35.hex_64.Thm_MoserTardos_Inst_pProb_running_le

set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}
variable [Fintype ι] [DecidableEq ι] [Fintype α]

theorem MoserTardosTheorem.pProb_running_le (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω'))
    {P : ι → α → ℝ} (hP : IsPMF P) (a₀ : α) {x : Fin n → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, pProb P (ev j) ≤ x j * ∏ k ∈ nbr vbl j, (1 - x k)) {t : ℕ} (ht : 0 < t) :
    pProb (tableLaw P t) (fun T => ∀ s < t, (logAt vbl ev (extend a₀ T) s).isSome) ≤
      (∑ j, x j / (1 - x j)) / t := by sorry
