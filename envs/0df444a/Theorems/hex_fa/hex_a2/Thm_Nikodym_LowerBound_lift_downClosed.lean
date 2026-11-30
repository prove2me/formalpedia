-- Prove2me | Theorems.hex_fa.hex_a2.Thm_Nikodym_LowerBound_lift_downClosed
-- name    : Nikodym.LowerBound.lift_downClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:25:17.324047+00:00
-- url     : https://prove2.me/theorems/faa2c761-718e-5df5-89b6-b39900e30eea
-- title:
--   Lower Bound: lift down Closed
-- statement:
--   Blueprint H03: the slack-variable lift of a divisor-closed set is divisor-closed.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Normalized.lean#L71-L75
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Normalized.lean#L71-L75

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.lift_downClosed (S : Set (Fin d → ℕ))
    (hS : ∀ α ∈ S, ∀ β : Fin d → ℕ, (∀ i, β i ≤ α i) → β ∈ S) :
    ∀ β ∈ lift S, ∀ γ : Fin (d + 1) → ℕ, (∀ i, γ i ≤ β i) → γ ∈ lift S := by sorry
