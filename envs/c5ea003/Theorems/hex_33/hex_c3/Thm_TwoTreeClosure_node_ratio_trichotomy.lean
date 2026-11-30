-- Prove2me | Theorems.hex_33.hex_c3.Thm_TwoTreeClosure_node_ratio_trichotomy
-- name    : TwoTreeClosure.node_ratio_trichotomy
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T00:22:59.753815+00:00
-- url     : https://prove2.me/theorems/33c3bb76-855c-42e5-9207-18edf59b1215
-- title:
--   Degenerate ratios cannot occur at a node except at the root.
-- statement:
--   Degenerate ratios cannot occur at a node except at the root.
--
--   ```lean
--   theorem TwoTreeClosure.node_ratio_trichotomy{m n : ℕ} (h : IsNode m n) (hroot : ¬ (m = 2 ∧ n = 1)) :
--       (n < m ∧ m < 2 * n) ∨ (2 * n < m ∧ m < 3 * n) ∨ 3 * n < m := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Bridges/TwoTreeClosure/TreeCore.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Bridges/TwoTreeClosure/TreeCore.lean#L159

-- Thm stub generated from Bridges/TwoTreeClosure/TreeCore.lean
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

theorem TwoTreeClosure.node_ratio_trichotomy{m n : ℕ} (h : IsNode m n) (hroot : ¬ (m = 2 ∧ n = 1)) :
    (n < m ∧ m < 2 * n) ∨ (2 * n < m ∧ m < 3 * n) ∨ 3 * n < m := by sorry
