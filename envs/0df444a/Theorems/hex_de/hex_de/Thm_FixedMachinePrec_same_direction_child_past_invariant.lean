-- Prove2me | Theorems.hex_de.hex_de.Thm_FixedMachinePrec_same_direction_child_past_invariant
-- name    : FixedMachinePrec.same_direction_child_past_invariant
-- status  : Proved
-- author  : @kj
-- created : 2026-12-01T13:09:03.22644+00:00
-- url     : https://prove2.me/theorems/dedeaa89-6231-5be7-9054-4c19a10cb07a
-- title:
--   Past-boundary invariant after a same-direction separator advance
-- statement:
--   In a feasible complete schedule, let the parent occupy the open interval between $a$ and $b$. Suppose inherited carry is upward closed, satisfies the old past-boundary invariant, and along with the fresh injection selects only high jobs on the parent. A separating left boundary $t$ of a child puts earlier high jobs in its predecessor cone. For a strict move from an actual boundary, assume the first promoted exception has no boundary predecessor, its parent predecessors are boundary descendants, and parent exchange minimality forbids swapping it with a carry job in the boundary slot. Then every unpruned qualifier at or before $t$ belongs to its weak predecessor cone. The conclusion covers inherited and sentinel starting boundaries too.
-- source:
--   K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, arXiv:2611.09392v1, §7, past-boundary invariant, proof for the unpruned list.

import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem same_direction_child_past_invariant {N m : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p)
    (S : List (Finset (Fin N))) (hs : IsFullSchedule p m Finset.univ S)
    (a t b : ℕ) (hat : a ≤ t) (htb : t < b) (ht : 1 ≤ t) (ht' : t ≤ S.length)
    (W carry injection low : Finset (Fin N)) :
    let τ := localTime S
    let row := fun r => S.getD (r-1) ∅
    (∀ x, x ∈ W ↔ a < τ x ∧ τ x < b) →
    (∀ x ∈ carry, ∀ y, p x y → y ∈ carry) →
    (∀ x ∈ carry, τ x ≤ a → x ∈ weakPredCone p (row a)) →
    (∀ x ∈ injection, a < τ x) →
    (∀ x ∈ W, x ∈ carry ∪ injection → x ∉ low) →
    (∀ x ∈ W, x ∉ low → τ x < t → x ∈ predCone p (row t)) →
    (0 < a → a < t → ∃ j ∈ W, τ j ≤ t ∧ j ∉ succCone p (row a) ∧
      (∀ z ∈ W, p z j → z ∈ succCone p (row a)) ∧
      (∀ y ∈ row a ∩ carry, ¬IsFullSchedule p m Finset.univ (swapJobs S j y))) →
    ∀ x ∈ carry ∪ injection, τ x ≤ t → x ∈ weakPredCone p (row t) := by sorry

end FixedMachinePrec
