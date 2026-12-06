-- Prove2me | Theorems.hex_e6.hex_de.Thm_ssc_tm_repeat
-- name    : ssc_tm_repeat
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:47.815067+00:00
-- url     : https://prove2.me/theorems/e6dedff0-ba8f-5c29-a02a-0338c053f1ae
-- title:
--   Exact time and tape bounds for repeated TM subroutines
-- statement:
--   A finite-state machine runs a sequence of subroutine segments on the same tape. Exactly one additional transition is used per restart and the whole computation stays in the common tape interval, through its final halt.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Implementation of repeated calls on a deterministic Turing machine

import Definitions.hex_6c.hex_ff.Def_SscRepeat
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem ssc_tm_repeat {q : ℕ} (body : Ssc.Machine q) (again : Fin (q+1) → Bool) (n : ℕ) (lo hi : ℤ)
    (start finish : ℕ → Ssc.Cfg q × ℤ) (time : ℕ → ℕ)
    (run : ∀ i≤n, Ssc.Segment body lo hi (start i) (time i) (finish i))
    (halt : ∀ i≤n, Turing.TM0.step body (finish i).1=none)
    (control : ∀ i≤n, again (finish i).1.q=decide (i<n))
    (next : ∀ i<n, start (i+1)=Ssc.restart (finish i)) :
    Ssc.Segment (Ssc.repeatTM body again) lo hi (start 0)
      ((Finset.range (n+1)).sum time+n) (finish n) ∧
    Turing.TM0.step (Ssc.repeatTM body again) (finish n).1=none := by sorry
