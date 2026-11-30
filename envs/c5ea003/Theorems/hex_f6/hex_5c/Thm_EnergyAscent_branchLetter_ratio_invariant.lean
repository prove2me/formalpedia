-- Prove2me | Theorems.hex_f6.hex_5c.Thm_EnergyAscent_branchLetter_ratio_invariant
-- name    : EnergyAscent.branchLetter_ratio_invariant
-- status  : Proved
-- author  : @raver1975
-- created : 2026-09-11T21:14:56.32058+00:00
-- url     : https://prove2.me/theorems/f65ce95e-ef38-4c4b-a326-68662d52a728
-- title:
--   Positional sufficiency.
-- statement:
--   **Positional sufficiency.**  The branch letter depends only on the ratio
--   `a : b`: any two triples with proportional legs carry the same letter.  This is
--   the formal statement that the letter channel is a function of position, not of
--   the individual magnitudes.
--
--   ```lean
--   theorem EnergyAscent.branchLetter_ratio_invariant{a b a' b' : ℤ} (hb : 0 < b) (hb' : 0 < b')
--       (h : a * b' = a' * b) : branchLetter a b = branchLetter a' b' := by sorry
--   ```
--
--   **Formalization Note** Transplanted verbatim from the Aether Catalog source `Combinatorics/EnergyAscentBerggrenLetters.lean`; the statement is byte-identical to the source declaration, elaborated with `autoImplicit` disabled in the platform environment.
-- source:
--   https://github.com/paulklemstine/Lean/blob/53c2925a02/Catalog/Combinatorics/EnergyAscentBerggrenLetters.lean#L183

-- Thm stub generated from Combinatorics/EnergyAscentBerggrenLetters.lean
import Mathlib
import Definitions.hex_3a.hex_8f.Def_Combinatorics_BerggrenTrees_Parent_hyp_lt
import Definitions.hex_dd.hex_9d.Def_Combinatorics_EnergyAscentBerggrenLetters

/-!
# Energy-Ascent I: the Berggren branch letter is exactly a ratio band

This file formalises the *control* experiment of the ENERGY-ASCENT round
(`ratio-band → b₁ exact 3000/3000`): the first Berggren / Barning–Hall branch
letter of a primitive Pythagorean triple is a **deterministic function of the
leg ratio `a / b` alone** — a purely positional (order-theoretic, magnitude)
quantity — and conversely the leg ratio band recovers the last generator used
to produce the triple.

We build directly on the catalog module
`Combinatorics.BerggrenTrees.Parent_hyp_lt`, reusing `IsPT`, `invB1`, `invB2`,
`invB3`, `parent_hyp_pos`, `parent_hyp_lt`.

## Main results

* `EnergyAscent.branch_one_iff`, `branch_two_iff`, `branch_three_iff`:
  positivity of the three inverse Barning–Hall parents is *equivalent* to an
  explicit band for the leg ratio, namely `4a < 3b`, `3b < 4a ∧ 3a < 4b`,
  `4b < 3a`.
* `EnergyAscent.branchLetter_eq_descent`: the band-defined letter agrees with
  the descent branch for every non-root primitive triple.
* `EnergyAscent.branchLetter_B1/B2/B3`: applying the `i`-th forward generator
  produces a triple whose ratio band is exactly `i` — the ratio band recovers
  the last letter, for *all* triples (not merely on a sample of 3000).
* `EnergyAscent.branchLetter_ratio_invariant`: the letter is a function of the
  ratio: two triples with `a * b' = a' * b` have the same letter.  This is the
  formal content of "the mechanism is positional".
-/

open EnergyAscent

open scoped Classical

/-! ## Elementary Pythagorean estimates -/



/-! ## The three branch conditions are ratio bands -/








/-! ## The branch letter -/

theorem EnergyAscent.branchLetter_ratio_invariant{a b a' b' : ℤ} (hb : 0 < b) (hb' : 0 < b')
    (h : a * b' = a' * b) : branchLetter a b = branchLetter a' b' := by sorry
