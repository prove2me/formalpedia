-- Prove2me | solution 1 for Cryptography.IsogenySIDH.two_isogeny_neighbours_card_le_three
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T04:54:07.258762+00:00
-- url     : https://prove2.me/submissions/f05e89c4-80b9-4b0b-b329-b86f2ee66399

-- Sol generated from Cryptography/IsogenySIDH/ModularTwoIsogeny.lean
import Mathlib
import Definitions.hex_b2.hex_17.Def_Cryptography_IsogenySIDH_ModularTwoIsogeny
import Definitions.hex_62.hex_ca.Def_Cryptography_IsogenySIDH_RadicalMontgomeryFormula
/-
# The radical Montgomery step is a genuine edge of the 2-isogeny graph

`RadicalMontgomeryFormula` produced an explicit rational map from `E_A` to a
generalized Montgomery curve with parameter `radTwoParam A α = (A+6)/(2α)`,
`α² = A + 2`.  That is a *local* verification: the formulas transport points.
This file supplies the *global* certificate that the construction really is a
2-isogeny, by checking it against the classical modular polynomial `Φ₂`.

The main results are:

* `jMont_radTwoParam` — the `j`-invariant of the target is
  `jQuot A = 16 (A²+12)³ / (A²-4)²`.  Remarkably the radical `α` cancels: the
  target `j` is a *rational* function of `A`.
* `jMont_model_independent` — the three Montgomery renormalisations of the
  quotient curve (obtained by moving each of its three two-torsion points to
  the origin, using the three radicals `√(A+2)`, `√(2-A)`, `√(A²-4)`) all have
  the same `j`-invariant `jQuot A`.  So the radical step is independent of the
  chosen model and of the sign of the radical.
* `modPoly2_jMont_jQuot` and `modPoly2_radical_step` — the pair
  `(j(E_A), j(E_{A'}))` is a zero of the level-2 modular polynomial `Φ₂`.  This
  is the definitive certificate of 2-isogeny, proved as a polynomial identity
  of degree 54 in `A`.
* `radChain_isTwoIsogenyPath` — an admissible radical walk traces a path in the
  2-isogeny graph, by induction along the walk.
* `two_isogeny_neighbours_card_le_three` — `Φ₂` is monic of degree three in each
  variable, so every vertex of the 2-isogeny graph has at most three neighbours;
  this bounds the branching of a radical walk and is what makes the walk a walk
  on a cubic (Ramanujan) graph.
-/

open Cryptography.IsogenySIDH

open Polynomial

variable {K : Type*} [Field K]

/-! ## `j`-invariants -/





/-! ## The three Montgomery models of the quotient -/








/-! ## The level-2 modular polynomial -/






/-! ## Radical walks are paths in the 2-isogeny graph -/






/-! ## Degree bound: the 2-isogeny graph is cubic -/


theorem modPoly2Y_eval (j y : K) : (modPoly2Y j).eval y = modPoly2 j y := by
  simp only [modPoly2Y, modPoly2, eval_add, eval_mul, eval_pow, eval_C, eval_X]
  ring

theorem modPoly2Y_natDegree (j : K) : (modPoly2Y j).natDegree = 3 :=
  natDegree_cubic one_ne_zero

theorem modPoly2Y_ne_zero (j : K) : modPoly2Y j ≠ 0 := by
  intro h
  have := modPoly2Y_natDegree j
  rw [h] at this
  simp at this


/-! ## How many Montgomery models does one `j`-invariant have? -/








open Cryptography.IsogenySIDH in
theorem solution[DecidableEq K] (j : K)
    (S : Finset K) (hS : ∀ y ∈ S, modPoly2 j y = 0) : S.card ≤ 3 := by
  have hsub : S ⊆ (modPoly2Y j).roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, mem_roots (modPoly2Y_ne_zero j), IsRoot, modPoly2Y_eval]
    exact hS y hy
  calc S.card ≤ (modPoly2Y j).roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card (modPoly2Y j).roots := Multiset.toFinset_card_le _
    _ ≤ (modPoly2Y j).natDegree := card_roots' _
    _ = 3 := modPoly2Y_natDegree j
