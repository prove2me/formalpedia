-- Prove2me | solution 1 for Cryptography.IsogenySIDH.two_torsion_shift_j_invariant
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T04:44:32.317219+00:00
-- url     : https://prove2.me/submissions/9786b2a3-935e-4f45-9f61-1929f083ef2e

-- Sol generated from Cryptography/IsogenySIDH/TwoIsogenyNeighbours.lean
import Mathlib
import Definitions.hex_b2.hex_17.Def_Cryptography_IsogenySIDH_ModularTwoIsogeny
import Definitions.hex_11.hex_ee.Def_Cryptography_IsogenySIDH_RadicalNonBacktracking
import Definitions.hex_d3.hex_a4.Def_Cryptography_IsogenySIDH_TwoIsogenyNeighbours
/-
# The three 2-isogenous neighbours of a Montgomery curve, explicitly

`ModularTwoIsogeny` computed the neighbour reached by the *radical* step — the
quotient of `E_A : y² = x³ + Ax² + x` by the rational two-torsion point `(0,0)`,
whose `j`-invariant is the rational function `jQuot A = 16(A²+12)³/(A²-4)²` —
and bounded the number of neighbours by three.  It did **not** say what the two
remaining neighbours are, so the possibility remained that the radical formulas
miss some 2-isogenies.  This file removes that gap; it is the previous cycle's
Conjecture 5 ("every Montgomery 2-neighbour arises radically").

The other two two-torsion points of `E_A` are `(r, 0)` with `r² + Ar + 1 = 0`.
Moving `(r,0)` to the origin gives another Montgomery model of the *same* curve,
whose parameter squared is

  `tShift A u = (A² - 3u - 9) / (-(u+2))`,   `u = A·r`,

and `u` is then a root of the *rational* quadratic `u² + A²u + A² = 0` — so the
two extra neighbours are conjugate over `K(√(A²-4))`, exactly as the geometry
predicts.  Feeding that model into the radical formula gives the neighbour

  `jOther A u = 16 (A² - 15u - 33)³ / ((-(u+2)) (A² + u - 1)²)`.

Results:

* `jMontSq`, `jQuotSq` — the observation, used implicitly in `ModularTwoIsogeny`,
  that both `j`-invariants depend on `A` only through `A²`; this is what lets us
  work with the *square* of the shifted Montgomery parameter and thereby avoid
  the square root `√(-Ar-2)` that the shifted model itself requires.
* `two_torsion_shift_j_invariant` — `jMontSq (tShift A u) = jMont A`: the shifted
  model really is a model of the same curve.  (Key identity:
  `(u+2)²(A²+u-1) = A²-4` modulo `u² + A²u + A² = 0`.)
* `modPoly2_jMont_jOther` — `Φ₂(j(E_A), jOther A u) = 0`: the two extra
  neighbours are genuine 2-isogeny neighbours.
* `two_isogeny_neighbours_complete` — **completeness**: if the three exhibited
  neighbours are pairwise distinct, then *every* solution of
  `Φ₂(j(E_A), Y) = 0` is one of them.  So the radical formula together with the
  two-torsion shift generates the whole 2-isogeny neighbourhood, and nothing is
  missed.
* `u_of_two_torsion`, `u_sum`, `u_prod`, `u_exists_iff_sq` — the dictionary
  between the two-torsion abscissa `r` and the parameter `u = A·r`, including
  the fact that the extra neighbours exist over `K` exactly when `A²(A²-4)` is a
  square, i.e. over `K(√(A²-4))`.
-/

set_option maxHeartbeats 1000000

open Cryptography.IsogenySIDH

variable {K : Type*} [Field K]

/-! ## Both `j`-invariants depend only on `A²` -/






/-! ## The two-torsion shift -/







/-- **The key identity.**  Modulo `u² + A²u + A² = 0` one has
`(u+2)²(A² + u - 1) = A² - 4`.  Every nondegeneracy statement below comes from
this. -/
theorem shift_key_identity {A u : K} (hu : u ^ 2 + A ^ 2 * u + A ^ 2 = 0) :
    (u + 2) ^ 2 * (A ^ 2 + u - 1) = A ^ 2 - 4 := by
  linear_combination (u + 3) * hu

theorem shift_ne_zero_left {A u : K} (hu : u ^ 2 + A ^ 2 * u + A ^ 2 = 0)
    (hd : A ^ 2 - 4 ≠ 0) : u + 2 ≠ 0 := by
  intro h
  apply hd
  rw [← shift_key_identity hu, h]
  ring

theorem shift_ne_zero_right {A u : K} (hu : u ^ 2 + A ^ 2 * u + A ^ 2 = 0)
    (hd : A ^ 2 - 4 ≠ 0) : A ^ 2 + u - 1 ≠ 0 := by
  intro h
  apply hd
  rw [← shift_key_identity hu, h]
  ring

theorem tShift_sub_four {A u : K} (hu2 : u + 2 ≠ 0) :
    tShift A u - 4 = (A ^ 2 + u - 1) / (-(u + 2)) := by
  simp only [tShift]
  field_simp
  ring





/-! ## Completeness of the neighbour list -/




open Cryptography.IsogenySIDH in
theorem solution{A u : K} (hu : u ^ 2 + A ^ 2 * u + A ^ 2 = 0)
    (hd : A ^ 2 - 4 ≠ 0) : jMontSq (tShift A u) = jMont A := by
  have hu2 : u + 2 ≠ 0 := shift_ne_zero_left hu hd
  have hu3 : A ^ 2 + u - 1 ≠ 0 := shift_ne_zero_right hu hd
  have e3 : tShift A u - 3 = (A ^ 2 - 3) / (-(u + 2)) := by
    simp only [tShift]; field_simp; ring
  have e4 : tShift A u - 4 = (A ^ 2 + u - 1) / (-(u + 2)) := tShift_sub_four hu2
  simp only [jMontSq, jMont, e3, e4]
  rw [← shift_key_identity hu]
  field_simp
