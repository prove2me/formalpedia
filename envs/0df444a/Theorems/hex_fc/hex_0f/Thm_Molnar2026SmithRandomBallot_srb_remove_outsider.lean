-- Prove2me | Theorems.hex_fc.hex_0f.Thm_Molnar2026SmithRandomBallot_srb_remove_outsider
-- name    : Molnar2026SmithRandomBallot.srb_remove_outsider
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:50:51.007952+00:00
-- url     : https://prove2.me/theorems/fc0fe5c8-cf74-5891-b070-bbae810cf9d2
-- title:
--   Proposition C.2: removing a Smith outsider
-- statement:
--   Withdrawing a candidate outside the Smith set keeps the Smith set and every remaining candidate's SRB probability.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Appendix C, Proposition C.2 (first part); Corollary 5.5 (xii)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem srb_remove_outsider {n : ℕ} {A : Finset α} {R : Profile α n} (hA : A.Nonempty) {d : α}
    (hd : d ∉ smith R A) :
    smith (restrict R (A.erase d)) (A.erase d) = smith R A ∧
      ∀ y, y ≠ d → srb (restrict R (A.erase d)) (A.erase d) y = srb R A y := by sorry

end Molnar2026SmithRandomBallot
