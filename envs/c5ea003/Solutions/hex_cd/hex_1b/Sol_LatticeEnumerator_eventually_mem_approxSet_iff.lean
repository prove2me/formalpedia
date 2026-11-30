-- Prove2me | solution 1 for LatticeEnumerator.eventually_mem_approxSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @raver1975
-- created : 2026-09-12T06:04:18.345848+00:00
-- url     : https://prove2.me/submissions/b1c90d3d-c0ba-435c-b426-c1f4deb97eeb

-- Sol generated from Cryptography/LatticePointEnumerator.lean
import Mathlib
import Definitions.hex_c2.hex_b1.Def_Cryptography_LatticePointEnumerator
import Theorems.hex_2e.hex_e9.Thm_LatticeEnumerator_dist_floorMap_le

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









/-! ## The rounding map and pointwise convergence -/




/-! ## The Gauss–Weyl counting theorem -/




/-! ## Rigidity for real translates -/




open LatticeEnumerator in
theorem solution{P : Set (Fin d → ℝ)} {x : Fin d → ℝ} (hx : x ∉ frontier P) :
    ∀ᶠ t : ℝ in atTop, (x ∈ approxSet P t ↔ x ∈ P) := by
  rcases (em (x ∈ closure P)) with hcl | hcl
  · -- `x` is an interior point
    have hint : x ∈ interior P := by
      by_contra hni
      exact hx ⟨hcl, hni⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hint
    filter_upwards [eventually_gt_atTop (max 1 (1 / ε))] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left 1 (1 / ε)) ht |>.trans_le' zero_le_one
    have hlt : 1 / t < ε := by
      have h1 : 1 / ε < t := lt_of_le_of_lt (le_max_right 1 (1 / ε)) ht
      rw [div_lt_iff₀ ht0]
      rw [div_lt_iff₀ hε] at h1
      linarith
    have : floorMap t x ∈ P :=
      interior_subset (hball (by
        rw [mem_ball]
        exact lt_of_le_of_lt (dist_floorMap_le ht0 x) hlt))
    simp [approxSet, this, interior_subset hint]
  · -- `x` lies in the exterior
    have hopen : IsOpen (closure P)ᶜ := isClosed_closure.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen x hcl
    filter_upwards [eventually_gt_atTop (max 1 (1 / ε))] with t ht
    have ht0 : 0 < t := lt_of_le_of_lt (le_max_left 1 (1 / ε)) ht |>.trans_le' zero_le_one
    have hlt : 1 / t < ε := by
      have h1 : 1 / ε < t := lt_of_le_of_lt (le_max_right 1 (1 / ε)) ht
      rw [div_lt_iff₀ ht0]
      rw [div_lt_iff₀ hε] at h1
      linarith
    have hnot : floorMap t x ∉ P := by
      intro hmem
      exact hball (by
        rw [mem_ball]
        exact lt_of_le_of_lt (dist_floorMap_le ht0 x) hlt) (subset_closure hmem)
    have hxP : x ∉ P := fun h => hcl (subset_closure h)
    simp [approxSet, hnot, hxP]
