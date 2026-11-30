-- Prove2me | solution 1 for LatticeEnumerator.measurableSet_approxSet
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T06:07:25.628698+00:00
-- url     : https://prove2.me/submissions/27a27e76-af9c-42e0-869c-986356e4ef2e

-- Sol generated from Cryptography/LatticePointEnumerator.lean
import Mathlib
import Definitions.hex_c2.hex_b1.Def_Cryptography_LatticePointEnumerator
import Theorems.hex_5b.hex_85.Thm_LatticeEnumerator_dilLattice_finite
import Theorems.hex_0d.hex_22.Thm_LatticeEnumerator_measurableSet_cube
import Theorems.hex_5c.hex_3f.Thm_LatticeEnumerator_mem_cube
import Theorems.hex_7e.hex_23.Thm_LatticeEnumerator_mem_dilLattice

/-!
# Lattice-point enumerators: asymptotics and rigidity

This file formalises the analytic core of the theory of *lattice-point enumerators*
`L_P(t) = |tP ∩ ℤ^d|` (`t > 0` a **real** dilation parameter) for bounded sets
`P ⊆ ℝ^d`, in the setting of the paper *A Fourier-analytic uniqueness theorem for
lattice-point enumerators*.

## Main definitions

* `LatticeEnumerator.shiftLattice P t y` : the set `{k ∈ ℤ^d : k/t - y ∈ P}` of lattice
  points of the dilated translate `t·(P + y)`.
* `LatticeEnumerator.dilLattice P t` : the lattice points `tP ∩ ℤ^d` (the case `y = 0`).
* `LatticeEnumerator.dilCount P t` : the lattice-point enumerator `L_P(t) = |tP ∩ ℤ^d|`.
* `LatticeEnumerator.shiftCount P t y` : the translated enumerator `|t(P + y) ∩ ℤ^d|`.
* `LatticeEnumerator.cube t k`, `LatticeEnumerator.floorMap t`,
  `LatticeEnumerator.approxSet P t` : the half-open `1/t`-cube attached to a lattice point,
  the coordinatewise rounding map `x ↦ ⌊t x⌋ / t`, and the union of the cubes attached to
  the counted lattice points.

## Main results

* `LatticeEnumerator.volume_approxSet` : the *exact* geometric identity
  `vol(A_t) = L_P(t) · t^{-d}`, where `A_t = {x : ⌊tx⌋/t ∈ P}` is a union of `L_P(t)`
  pairwise disjoint cubes of side `1/t`.
* `LatticeEnumerator.tendsto_dilCount_div` : the Gauss–Weyl counting theorem
  `L_P(t)/t^d → vol(P)` as `t → ∞`, for every bounded set with null topological frontier
  (Jordan measurable set).  The proof combines the exact identity above with dominated
  convergence, the domination coming from the fact that all the sets `A_t`, `t ≥ 1`, live
  in one fixed ball.
* `LatticeEnumerator.volume_eq_of_dilCount_eq` : two bounded Jordan measurable sets with
  the same real-parameter enumerator have the same volume.
* `LatticeEnumerator.volume_eq_of_dilCount_eq_convex` : the same statement for convex
  bodies, where Jordan measurability is automatic.
* `LatticeEnumerator.eq_of_shiftCount_eq` : a rigidity theorem.  If the enumerators of
  **all real translates** of two bounded sets agree, the sets are *equal* (not merely equal
  almost everywhere).  This isolates exactly where the difficulty of the integer-translate
  theorem lies: with real translates the periodisation is faithful at small `t`.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology

open LatticeEnumerator

variable {d : ℕ}

/-! ## Definitions -/










/-! ## Finiteness of the counted lattice sets -/




/-! ## The cube decomposition -/





/-- `A_t` is the union of the cubes attached to the counted lattice points. -/
lemma approxSet_eq_iUnion (P : Set (Fin d → ℝ)) {t : ℝ} (ht : 0 < t) :
    approxSet P t = ⋃ k ∈ dilLattice P t, cube t k := by
  ext x
  simp only [approxSet, Set.mem_setOf_eq, Set.mem_iUnion, mem_dilLattice, exists_prop]
  constructor
  · intro hx
    exact ⟨fun i => ⌊t * x i⌋, hx, (mem_cube ht).2 fun i => rfl⟩
  · rintro ⟨k, hk, hxk⟩
    have hfl : floorMap t x = fun i => (k i : ℝ) / t := by
      funext i; simp [floorMap, (mem_cube ht).1 hxk i]
    rw [hfl]; exact hk




/-! ## The rounding map and pointwise convergence -/




/-! ## The Gauss–Weyl counting theorem -/




/-! ## Rigidity for real translates -/




open LatticeEnumerator in
theorem solution{P : Set (Fin d → ℝ)} (hP : Bornology.IsBounded P) {t : ℝ}
    (ht : 0 < t) : MeasurableSet (approxSet P t) := by
  rw [approxSet_eq_iUnion P ht]
  exact (dilLattice_finite hP ht).measurableSet_biUnion fun k _ => measurableSet_cube t k
