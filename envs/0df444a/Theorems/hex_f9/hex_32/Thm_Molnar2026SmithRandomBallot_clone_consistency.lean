-- Prove2me | Theorems.hex_f9.hex_32.Thm_Molnar2026SmithRandomBallot_clone_consistency
-- name    : Molnar2026SmithRandomBallot.clone_consistency
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:47:03.538099+00:00
-- url     : https://prove2.me/theorems/f93244fd-9eae-593c-aaad-0ca6fc952aad
-- title:
--   Proposition C.3 / Corollary 5.5 (xiii): clone consistency
-- statement:
--   If candidate c is replaced on every ballot, in its former position, by a contiguous block of clones forming a nonempty set C (in any order per voter), then every other original candidate keeps her SRB probability and the clones together receive the original probability of c.
-- source:
--   G. Molnar, The Smith Random Ballot, arXiv:2612.13214 (2026), Appendix C, Proposition C.3; Corollary 5.5 (xiii)

import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
import Mathlib

namespace Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem clone_consistency {α : Type*} [DecidableEq α] {n : ℕ} {A C : Finset α} {R R' : Profile α n} {c : α}
    (hn : Odd n) (hR : IsProfileOn A R) (hc : c ∈ A) (hC : C.Nonempty)
    (hCA : Disjoint C (A.erase c))
    (hR' : ∀ i, ∃ p q L : List α, R i = p ++ c :: q ∧ R' i = p ++ L ++ q ∧ L.Nodup ∧
      L.toFinset = C) :
    (∀ y ∈ A, y ≠ c → srb R' (A.erase c ∪ C) y = srb R A y) ∧
      ∑ z ∈ C, srb R' (A.erase c ∪ C) z = srb R A c := by sorry

end Molnar2026SmithRandomBallot
