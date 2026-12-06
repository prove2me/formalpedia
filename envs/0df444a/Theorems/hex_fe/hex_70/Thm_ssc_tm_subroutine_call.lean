-- Prove2me | Theorems.hex_fe.hex_70.Thm_ssc_tm_subroutine_call
-- name    : ssc_tm_subroutine_call
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:50.393214+00:00
-- url     : https://prove2.me/theorems/fe706b39-f1b2-592b-9aad-d21792c8b540
-- title:
--   A bounded TM subroutine runs correctly inside caller storage
-- statement:
--   A halting input computation can be run at any offset in a prepared interval of an arbitrary caller tape. It halts with the same answer after exactly the same number of actual transitions and preserves all storage outside the interval.
-- source:
--   T. Koana, S. Kumabe and J. Nederlof, Subexponential-Time Algorithms for k-Set Cover and Hamiltonicity via Containers, revision b9bb2e1, Appendix A, finite-state simulation

import Definitions.hex_a1.hex_8b.Def_SscTapeInterval

theorem ssc_tm_subroutine_call {q : ℕ} (M : Ssc.Machine q) (word : List Ssc.Symbol) (answer : List Bool → Prop)
    (t space maxBits : ℕ) (run : Ssc.HaltsUsing M word answer t space)
    (lengthBound : ∀ bits, answer bits → bits.length≤maxBits) (base : ℤ) (start : Ssc.Cfg q × ℤ)
    (prepared : Ssc.SameInterval base (-(space:ℤ)) ((space:ℤ)+maxBits) (Turing.TM0.init word,0) start) :
    ∃ (finish : Ssc.Cfg q × ℤ) (bits : List Bool),
      Ssc.Segment M (-(space:ℤ)+base) (((space:ℤ)+maxBits)+base) start t finish ∧
      Turing.TM0.step M finish.1=none ∧ Ssc.outputAt finish.1 bits ∧ answer bits ∧
      (-(space:ℤ)+base≤finish.2 ∧ finish.2≤(space:ℤ)+base) ∧
      ∀ i : ℤ, (i < -(space : ℤ) + base ∨ (space : ℤ) + (maxBits : ℤ) + base < i) → Ssc.cell finish i=Ssc.cell start i := by sorry
