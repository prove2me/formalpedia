-- Prove2me | Theorems.hex_f6.hex_dd.Thm_PvsNP_ScheduledShiftSubsetSum_two_track_shift_game
-- name    : PvsNP.ScheduledShiftSubsetSum.two_track_shift_game
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-06T10:18:34.71537+00:00
-- url     : https://prove2.me/theorems/f6dd234a-ab79-5748-9c8b-9d106f344edb
-- title:
--   Two-track Boolean shift blocks implement a quantified displacement game
-- statement:
--   Start with a Boolean profile on the integer line and a second track of zeros. Each block copies the first track to both tracks, shifts each track to the right by its own nonnegative number of unit steps, and combines the two bits at each site by either OR or AND into the first track, clearing the second track. The list of blocks is presented in reverse physical order. Prove that the final bit at an integer query is one exactly when a displacement game succeeds. For each OR block existentially choose one of its two shifts. For each AND block universally choose one of its two shifts. Subtract the chosen displacement from the query and continue in the given list order. After all choices, test the original profile at the resulting address.
-- source:
--   A two-channel local implementation of the quantified subset-sum game, related to Section 2 of Fearnley and Jurdziński, https://arxiv.org/abs/1302.3109.

import Mathlib

set_option autoImplicit false

theorem PvsNP.ScheduledShiftSubsetSum.two_track_shift_game (seed : ℤ → Bool) (moves : List (Bool × ℕ × ℕ)) (target : ℤ) :
    let applyBlock := fun (move : Bool × ℕ × ℕ) (state : (ℤ → Bool) × (ℤ → Bool)) =>
      let firstTick := fun (s : (ℤ → Bool) × (ℤ → Bool)) => (fun x => s.1 (x-1), s.2)
      let secondTick := fun (s : (ℤ → Bool) × (ℤ → Bool)) => (s.1, fun x => s.2 (x-1))
      let shifted := Nat.iterate secondTick move.2.2
        (Nat.iterate firstTick move.2.1 (state.1, state.1))
      ((fun x => if move.1 then shifted.1 x && shifted.2 x else shifted.1 x || shifted.2 x),
        fun _ : ℤ => false)
    let game := moves.foldr (fun (move : Bool × ℕ × ℕ) (tail : ℤ → Prop) x =>
      if move.1 then ∀ bit : Bool, tail (x - if bit then move.2.2 else move.2.1)
      else ∃ bit : Bool, tail (x - if bit then move.2.2 else move.2.1)) (fun x => seed x = true)
    (moves.foldr applyBlock (seed, fun _ => false)).1 target = true ↔ game target := by sorry
