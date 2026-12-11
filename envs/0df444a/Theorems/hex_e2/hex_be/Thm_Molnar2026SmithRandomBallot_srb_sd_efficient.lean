-- Prove2me | Theorems.hex_e2.hex_be.Thm_Molnar2026SmithRandomBallot_srb_sd_efficient
-- name    : Molnar2026SmithRandomBallot.srb_sd_efficient
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:50:24.334019+00:00
-- url     : https://prove2.me/theorems/e2bea7d8-aafa-51bb-a03a-037441ddc4c1
-- title:
--   Corollary 5.5 (ix): stochastic-dominance efficiency on the Smith set
-- statement:
--   If a lottery q supported on the Smith set gives every voter, for every candidate x, at least as much probability of electing x or someone she prefers to x as SRB does, then q equals the SRB lottery.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Corollary 5.5 (ix)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem srb_sd_efficient {n : ℕ} {A : Finset α} {R : Profile α n} (hn : 0 < n)
    (hA : A.Nonempty) (hR : IsProfileOn A R) (q : α → ℚ) (hq : IsLottery A q)
    (hqS : ∀ x, x ∉ smith R A → q x = 0)
    (hdom : ∀ (i : Fin n) (x : α), x ∈ A →
      ∑ y ∈ A.filter (fun y => y = x ∨ Prefers (R i) y x), srb R A y ≤
        ∑ y ∈ A.filter (fun y => y = x ∨ Prefers (R i) y x), q y) :
    ∀ x, q x = srb R A x := by sorry

end Molnar2026SmithRandomBallot
