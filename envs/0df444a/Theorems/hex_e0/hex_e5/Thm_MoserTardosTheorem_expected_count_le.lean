-- Prove2me | Theorems.hex_e0.hex_e5.Thm_MoserTardosTheorem_expected_count_le
-- name    : MoserTardosTheorem.expected_count_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:49:10.427108+00:00
-- url     : https://prove2.me/theorems/e0e563fe-dc64-466b-a319-f33bb97f981d
-- title:
--   Moser Tardos Theorem: expected count le
-- statement:
--   **The Moser–Tardos theorem.** Under the condition of the Lovász Local Lemma, the expected
--   number of resamplings of event `j` among the first `t` steps, on a random table of depth `t`, is
--   at most `x j / (1 - x j)`.
--
--   Source: https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L179-L185
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/Solution.lean#L179-L185

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Definitions.hex_fa.hex_29.Def_MoserTardosTheorem_Solution
public import Theorems.hex_0d.hex_ab.Thm_MoserTardos_Inst_expected_count_le

set_option autoImplicit true
@[expose] public section
public section
open MoserTardosTheorem
open Finset
variable {ι α : Type*} {n : ℕ}
variable [Fintype ι] [DecidableEq ι] [Fintype α]

theorem MoserTardosTheorem.expected_count_le (vbl : Fin n → Finset ι) (ev : Fin n → (ι → α) → Prop)
    (hdep : ∀ j (ω ω' : ι → α), (∀ i ∈ vbl j, ω i = ω' i) → (ev j ω ↔ ev j ω'))
    {P : ι → α → ℝ} (hP : IsPMF P) (a₀ : α) {x : Fin n → ℝ} (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, pProb P (ev j) ≤ x j * ∏ k ∈ nbr vbl j, (1 - x k)) (j : Fin n) (t : ℕ) :
    pE (tableLaw P t) (fun T => (count vbl ev (extend a₀ T) j t : ℝ)) ≤ x j / (1 - x j) := by sorry
