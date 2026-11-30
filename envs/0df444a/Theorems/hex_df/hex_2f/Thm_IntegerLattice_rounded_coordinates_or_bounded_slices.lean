-- Prove2me | Theorems.hex_df.hex_2f.Thm_IntegerLattice_rounded_coordinates_or_bounded_slices
-- name    : IntegerLattice.rounded_coordinates_or_bounded_slices
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-11-27T17:36:03.646064+00:00
-- url     : https://prove2.me/theorems/df2f664e-ff2a-451e-aa09-169332e37254
-- title:
--   Rounding in a lattice basis or branching on a bounded coordinate interval
-- statement:
--   Given a lattice basis, its dual, and a uniform bound C on the products of corresponding primal and dual norms, either componentwise nearest-integer rounding gives a point within ε of the center, or there is an explicit coordinate whose integer values within the unit ball all lie in a specified interval of 2H+1 consecutive integers. The interval is centered at the floor of the corresponding center coordinate.
-- source:
--   Coordinate-rounding and lattice slicing for the fixed-dimensional integer feasibility algorithm in Koana and Kumabe, High-Multiplicity Bin Packing is FPT, Lemma 5. Related to the lattice and hyperplane argument in H. W. Lenstra Jr., Integer Programming with a Fixed Number of Variables (1983), Section 1.

import Mathlib

namespace IntegerLattice

theorem rounded_coordinates_or_bounded_slices {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n))
    (u : Fin n → EuclideanSpace ℝ (Fin n)) (dual : ∀ i x, b.repr x i = inner ℝ (u i) x)
    (C H : ℕ) (hH : 0 < H) (shape : ∀ i, ‖b i‖ * ‖u i‖ ≤ (C : ℝ))
    (ε : ℝ) (limit : (n : ℝ) * C ≤ 2 * ε * (H : ℝ)) :
    ‖p - ∑ i, ((round (b.repr p i) : ℤ) : ℝ) • b i‖ ≤ ε ∨
    ∃ i : Fin n, ‖u i‖ ≤ (H : ℝ) ∧ ∀ z : Fin n → ℤ, ‖(∑ j, (z j : ℝ) • b j) - p‖ ≤ 1 →
      z i ∈ Finset.Icc (⌊b.repr p i⌋ - (H : ℤ)) (⌊b.repr p i⌋ + (H : ℤ)) := by sorry

end IntegerLattice
