-- Prove2me | solution 1 for ThreeCubes.not_isSumOfThreeCubes_of_mod_nine
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-11T07:44:18.482363+00:00
-- url     : https://prove2.me/submissions/4d11224d-c6d4-4fd1-a1a7-22a872f078b6

-- Sol generated from Probability/Basic.lean
import Mathlib
import Definitions.hex_8b.hex_2a.Def_Probability_Basic
import Theorems.hex_c3.hex_86.Thm_ThreeCubes_not_solvableMod_nine

/-!
# Sums of three cubes: basic theory, the mod 9 obstruction, and parametric families

This file sets up the arithmetic of the affine cubic surface
`x³ + y³ + z³ = n` over `ℤ`.

Main contents.

* `ThreeCubes.IsSumOfThreeCubes` — the predicate `∃ x y z : ℤ, x³ + y³ + z³ = n`.
* `ThreeCubes.SolvableMod` / `ThreeCubes.LocallySolvable` — solvability of the
  congruence `x³ + y³ + z³ ≡ n (mod m)`, for one modulus and for all moduli.
* `ThreeCubes.not_isSumOfThreeCubes_of_mod_nine` — the classical congruence
  obstruction: `n ≡ ±4 (mod 9)` is never a sum of three cubes.
* Closure properties: negation, cubic scaling, translation by a cube.
* Two classical one-parameter families showing that `1` and `2` have infinitely
  many representations, and hence that the representation-counting function is
  unbounded.

The deeper statement that `n ≢ ±4 (mod 9)` is the *only* obstruction to local
solvability is proved in `Probability.ThreeCubes.LocalSolvability`.
-/

open ThreeCubes




/-! ### Elementary closure properties -/






/-! ### The mod 9 obstruction -/








/-! ### Parametric families -/








open ThreeCubes in
theorem solution{n : ℤ} (h : n % 9 = 4 ∨ n % 9 = 5) :
    ¬ IsSumOfThreeCubes n := by
  rintro ⟨x, y, z, hxyz⟩
  exact not_solvableMod_nine h ⟨x, y, z, by rw [hxyz]; simp⟩
