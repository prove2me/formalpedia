-- Prove2me | solution 1 for PythHydra.exists_addr
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-17T13:29:02.239396+00:00
-- url     : https://prove2.me/submissions/c649f3cc-e7a4-46fd-81a0-2068ab33dc96

-- Sol generated from Geometry/PythagoreanHydra/BerggrenAddress.lean
import Mathlib
import Definitions.hex_74.hex_a8.Def_Geometry_PythagoreanHydra_BerggrenAddress
import Definitions.hex_cf.hex_f0.Def_Geometry_PythagoreanHydra_BerggrenDescent
import Theorems.hex_e8.hex_dd.Thm_PythHydra_exists_addr_of_reach

/-!
# The address function of the Berggren tree

The second front of the research mission asks whether the first-order theory of the
Berggren tree *with its address function* (word ↦ triple) can encode Diophantine
machines, producing a Matiyasevich-style undecidability phenomenon.

Here we prove the opposite, in the strongest form available: the address function

`addr : List BStep → ℤ × ℤ × ℤ`,  `addr [] = (3,4,5)`,  `addr (s :: w) = bergₛ (addr w)`

is a **computable bijection** from the free monoid on three letters onto the set of
primitive Pythagorean triples with odd first leg (`addr_bijective`), its inverse is
computed by the inverse Berggren moves (`parent_addr_cons`), and membership is decidable
(`decidableReach` in `BerggrenDescent.lean`).  The Berggren tree is therefore *free*: no
two addresses collide, and the word can be read off from the triple by descent.  In
particular the address relation is decidable, so no undecidable Diophantine phenomenon
can be encoded in it.

The key computation is that the coordinates `uu`, `vv` used by the parent map recover the
parent triple exactly:  `uu (bergA a b c) = a`, `vv (bergA a b c) = -b`, and similarly
`(a, b)` for `bergB` and `(-a, b)` for `bergC` — the *sign pattern* of `(uu, vv)` is
precisely the label of the last Berggren move.
-/

open PythHydra

/-! ### Recovering the last move from the sign pattern -/













/-! ### Hypotenuse estimates -/





/-! ### The address function -/














example : addr [BStep.B, BStep.B] = (119, 120, 169) := by decide


open PythHydra in
theorem solution{a b c : ℤ} (h : IsPPT a b c) : ∃ w : List BStep, addr w = (a, b, c) :=
  exists_addr_of_reach ((reach_iff_isPPT a b c).mpr h)
