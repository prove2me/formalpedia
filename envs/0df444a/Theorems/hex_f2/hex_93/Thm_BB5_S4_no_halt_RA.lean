-- Prove2me | Theorems.hex_f2.hex_93.Thm_BB5_S4_no_halt_RA
-- name    : BB5.S4_no_halt_RA
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-09T16:33:53.120177+00:00
-- url     : https://prove2.me/theorems/f293047a-73d7-5760-a35b-0cb536c36066
-- title:
--   4-state machines whose first transition is $xRA$ never halt
-- statement:
--   Let $M$ be a 4-state, 2-symbol Turing machine started on the all-zero tape in state $A$. Suppose its transition $\delta(A,0)$ moves the head **right** and stays in state $A$ (it writes either symbol). Then $M$ never halts: it keeps reading blank cells in state $A$ and moving right forever.
--
--   This is the 4-state analogue of `BB5.no_halt_RA`, one branch of the Tree Normal Form case split on the first transition.
-- source:
--   The bbchallenge Collaboration, Determination of the fifth Busy Beaver value, arXiv:2509.12337, Theorem 6.3 (S(4) = 107; confirms A. Brady, Math. Comp. 40 (1983)); Coq-BB5 https://github.com/ccz181078/Coq-BB5

import Mathlib
import Definitions.hex_06.hex_a4.Def_FCP_BusyBeaver

namespace BB5

theorem S4_no_halt_RA (M : FCP.BusyBeaver.TM 4)
    (hA0 : (M.trans ⟨0, by omega⟩ false).2.1 = true ∧
           (M.trans ⟨0, by omega⟩ false).2.2 = some ⟨0, by omega⟩) :
    ∀ t : ℕ, FCP.BusyBeaver.run M (FCP.BusyBeaver.init (by omega)) t ≠ none := by
  sorry

end BB5
