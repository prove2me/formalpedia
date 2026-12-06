-- Prove2me | Theorems.hex_e2.hex_7a.Thm_ssc_tm_segment
-- name    : ssc_tm_segment
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:35.452005+00:00
-- url     : https://prove2.me/theorems/e27a99cb-88d9-5605-a026-8cc241884b89
-- title:
--   A bounded segment is an actual portion of a Turing-machine run
-- statement:
--   Appending a length-$t$ segment of Mathlib's transition relation to a reached configuration advances the execution by exactly $t$ transitions. Every head position in that segment is in its certified tape interval.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, TM realization of the time and space assertions

import Definitions.hex_e6.hex_0f.Def_SscTapes

theorem ssc_tm_segment {q : ℕ} {M : Ssc.Machine q} {lo hi : ℤ}
    {z w : Ssc.Cfg q × ℤ} {t t₀ : ℕ} (input : List Ssc.Symbol)
    (start : Ssc.after M input t₀ = some z) (seg : Ssc.Segment M lo hi z t w) :
    Ssc.after M input (t₀+t) = some w ∧
    ∀ j, j ≤ t → ∀ u : Ssc.Cfg q × ℤ,
      Ssc.after M input (t₀+j) = some u → lo ≤ u.2 ∧ u.2 ≤ hi := by sorry
