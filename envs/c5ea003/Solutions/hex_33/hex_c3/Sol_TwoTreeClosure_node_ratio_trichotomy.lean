-- Prove2me | solution 1 for TwoTreeClosure.node_ratio_trichotomy
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T07:13:25.656623+00:00
-- url     : https://prove2.me/submissions/03f324bb-8b0e-4c2d-bbd1-c7364d5188b9

-- Sol generated from Bridges/TwoTreeClosure/TreeCore.lean
import Mathlib
import Definitions.hex_cd.hex_8b.Def_Bridges_TwoTreeClosure_TreeCore

/-!
# The Berggren / Price tree of primitive Pythagorean triples: nodes, letters, blindness

This file develops the ternary Berggren tree in its Price coordinates: nodes are
pairs `(m, n)` with `m > n ≥ 1`, `gcd m n = 1` and `m + n` odd, the root is `(2,1)`,
and the three children of `(m, n)` are

* `A : (m, n) ↦ (2m - n, m)`,
* `B : (m, n) ↦ (2m + n, m)`,
* `C : (m, n) ↦ (m + 2n, n)`.

The triple attached to a node is `(m² - n², 2mn, m² + n²)`.

Main results.

* `isNode_childA/B/C`, `parent_*` : the tree is well defined and every non-root node
  has a unique parent, given by the *ascent letter* `letterOf`.
* `isNode.inTree` : **coverage** — every node in the arithmetic sense is reachable
  from the root `(2,1)`; the letter of a node is exactly the branch taken by its parent.
* `letterOf_blind_of_residue` : **residue dials are blind.**  For *every* modulus
  `M ≥ 1` and every scale `t ≥ 1` there are three nodes with hypotenuses all
  congruent to `1 mod M` and with the three distinct ascent letters.  Hence no
  function of `hyp mod M` computes the ascent letter (`residue_dial_letterBlind`),
  in particular no Gauss-sum style dial on `N mod 720720`.
* `letterOf_blind_of_magnitude` : **magnitude mirrors are blind.**  There is an
  infinite family of hypotenuses realised by two different nodes with *different*
  letters, e.g. `505 = 19² + 12² = 21² + 8² = 5 · 101`.  Hence no function of the
  hypotenuse itself — monotone or not — computes the ascent letter
  (`magnitude_probe_letterBlind`).
* `parityProfile_constant` : structural sensors (leg parities, Lorentz form) are
  *exactly* constant on the tree, so they are blind for trivial reasons.
-/

open TwoTreeClosure

/-! ### Nodes -/







/-! ### Children -/








/-! ### Ascent letters -/






/-! ### Reachability from the root, and coverage -/








/-! ### Blindness -/


/-! #### Strength 1–2: residue dials -/





/-! #### Strength 4: magnitude mirrors -/





/-! #### Strength 3: structurally constant sensors -/





/-! ### Branching base: the tree is exactly ternary

The ascent letter of a child names the branch that produced it, so the three
children of a node are pairwise distinct and each child remembers its parent.
Consequently the depth-`h` descendant set of any node has exactly `3 ^ h`
elements: the branching base of the Berggren/Price tree is pinned at `3`.
-/
















/-! ### The tree is free: injective child maps with disjoint ranges -/





open TwoTreeClosure in
theorem solution{m n : ℕ} (h : IsNode m n) (hroot : ¬ (m = 2 ∧ n = 1)) :
    (n < m ∧ m < 2 * n) ∨ (2 * n < m ∧ m < 3 * n) ∨ 3 * n < m := by
  obtain ⟨hn, hnm, hcop, hpar⟩ := h
  rcases lt_trichotomy m (2 * n) with h1 | h1 | h1
  · exact Or.inl ⟨hnm, h1⟩
  · -- `m = 2n` forces `n ∣ m`, hence `n = 1` and we are at the root
    exfalso
    have hdvd : n ∣ m := ⟨2, by omega⟩
    have : n ∣ Nat.gcd m n := Nat.dvd_gcd hdvd dvd_rfl
    rw [hcop] at this
    have : n = 1 := Nat.eq_one_of_dvd_one this
    exact hroot ⟨by omega, this⟩
  · rcases lt_trichotomy m (3 * n) with h2 | h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · -- `m = 3n` forces `n = 1`, and then the parity condition fails
      exfalso
      have hdvd : n ∣ m := ⟨3, by omega⟩
      have : n ∣ Nat.gcd m n := Nat.dvd_gcd hdvd dvd_rfl
      rw [hcop] at this
      have hn1 : n = 1 := Nat.eq_one_of_dvd_one this
      omega
    · exact Or.inr (Or.inr h2)
