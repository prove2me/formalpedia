-- Prove2me | solution 1 for Cryptography.IsogenySIDH.backtracking_at_sqrt_three_char_five
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-13T18:19:43.061045+00:00
-- url     : https://prove2.me/submissions/c76ce188-1528-4462-87ac-feea9d07768c

-- Sol generated from Cryptography/IsogenySIDH/BacktrackingCharacteristic.lean
import Mathlib
import Definitions.hex_b2.hex_17.Def_Cryptography_IsogenySIDH_ModularTwoIsogeny
import Definitions.hex_62.hex_ca.Def_Cryptography_IsogenySIDH_RadicalMontgomeryFormula
import Definitions.hex_11.hex_ee.Def_Cryptography_IsogenySIDH_RadicalNonBacktracking
import Theorems.hex_84.hex_8a.Thm_Cryptography_IsogenySIDH_two_step_return_iff
/-
# The exceptional `j`-invariant `0` is a characteristic phenomenon

`RadicalNonBacktracking.lean` proved that, over a field containing no primitive
cube root of unity, a radical 2-isogeny walk can return to its starting
`j`-invariant after two steps only when

`j ∈ {0, -3375, 287496}`,

and it exhibited backtracking at `-3375` and at `287496`.  The value `0` was
left as a *possible* exception: it enters the classification only through the
degenerate case `btDen A = 0` of the cube-root branch, and the previous cycle's
`FUTURE_DIRECTIONS.md` conjectured (Conjecture 2) that it too is attained.

This file settles that question, and the answer is a **correction** of the
conjecture:

* `btNum_btDen_no_common_root` — the two comparison polynomials
  `btNum A = A² + 60A + 132` and `btDen A = 4(A²-3)(A-2)` have **no common
  root** in any field whose characteristic avoids `2, 3, 5, 11`.  The proof is
  an explicit elimination: a common root forces `A = 2` (excluded, since
  `btNum 2 = 2⁸`) or `A² = 3` together with `15(4A+9) = 0`, whence
  `16·3 = (4A)² = 81`, i.e. `33 = 0`.
* `radical_two_step_nonbacktracking_sharp` — consequently the exceptional set
  shrinks: away from characteristic `2, 3, 5, 11`, and over a field with no
  primitive cube root of unity, two-step backtracking forces
  `j ∈ {-3375, 287496}`.  The value `0` is **not** exceptional.
* `radChain_two_step_nonbacktracking_sharp` — the walk-level version.
* Sharpness in the excluded characteristics: `backtracking_at_zero_char_three`
  and `backtracking_at_sqrt_three_char_five` show that in characteristic `3`
  (at `A = 0`) and in characteristic `5` (at `A² = 3`) backtracking at `j = 0`
  really does occur, so the hypotheses `(3 : K) ≠ 0` and `(5 : K) ≠ 0` cannot be
  dropped; `backtracking_at_six_char_eleven` shows that in characteristic `11`
  the `j = 0` locus `A² = 3` collapses onto the principal branch `A = 6`, which
  is why `11` also has to be excluded from the elimination even though it
  produces no new exceptional value.
* `char_five_backtracking_exists` makes the characteristic-`5` counterexample
  unconditional by producing it over `AlgebraicClosure (ZMod 5)`.

So the final statement of the two-step non-backtracking theorem is: outside of
characteristics `2, 3, 5, 11`, and outside of fields containing a primitive cube
root of unity, **exactly two** `j`-invariants can backtrack, namely the CM
values `-3375` (discriminant `-7`) and `287496` (discriminant `-16`).
-/

set_option maxHeartbeats 1000000

open Cryptography.IsogenySIDH

variable {K : Type*} [Field K]

/-! ## Eliminating the degenerate branch -/



/-! ## The sharpened classification -/





/-! ## Sharpness in the excluded characteristics -/

/-- A helper: whenever `btNum A = 0` and `btDen A = 0`, two-step backtracking
does occur (this is the degenerate branch of `backtrackPoly`). -/
theorem backtracking_of_common_root {A α : K} (h2 : (2 : K) ≠ 0) (hα : α ≠ 0)
    (hsq : α ^ 2 = A + 2) (hd : A ^ 2 - 4 ≠ 0) (hn : btNum A = 0) (hv : btDen A = 0) :
    jQuot (radTwoParam A α) = jMont A := by
  refine (two_step_return_iff h2 hα hsq hd).mpr ?_
  simp only [backtrackPoly, hn, hv]
  ring





/-! ## An unconditional counterexample in characteristic five -/

private lemma fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

attribute [local instance] fact_prime_five




open Cryptography.IsogenySIDH in
theorem solution{A α : K} (h5 : (5 : K) = 0)
    (hA : A ^ 2 = 3) (hα : α ≠ 0) (hsq : α ^ 2 = A + 2) :
    jQuot (radTwoParam A α) = jMont A ∧ jMont A = 0 := by
  have h2 : (2 : K) ≠ 0 := by
    intro h
    have : (1 : K) = 0 := by linear_combination h5 - 2 * h
    exact one_ne_zero this
  have hd : A ^ 2 - 4 ≠ 0 := by
    intro h
    have : (1 : K) = 0 := by linear_combination -h + hA
    exact one_ne_zero this
  have hn : btNum A = 0 := by
    simp only [btNum]; linear_combination hA + (12 * A + 27) * h5
  have hv : btDen A = 0 := by
    simp only [btDen]; linear_combination (4 * A - 8) * hA
  refine ⟨backtracking_of_common_root h2 hα hsq hd hn hv, ?_⟩
  rw [jMont, div_eq_zero_iff]
  left
  have : A ^ 2 - 3 = 0 := by linear_combination hA
  rw [this]; ring
