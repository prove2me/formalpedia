-- Prove2me | Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
-- name    : RectangleTilingsNeutralShellThree
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:35:30.553479+00:00
-- url     : https://prove2.me/theorems/07e336c9-f2cb-5e63-9c9a-292a9d7e67e9
-- title:
--   RectangleTilingsNeutralShellThree

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Tactic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands

/-!
# Positive neutral shells in dimension three

A shell is filled by peeling the periodic inner direction first.
The first two slabs retain a periodic outer side. All later slabs
retain the periodic inner interval.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

private theorem two_complementary_axes_three (periodic : Fin 3) :
    ∃ i j : Fin 3, i ≠ j ∧ i ≠ periodic ∧ j ≠ periodic ∧
      ∀ k, k ≠ i → k ≠ j → k = periodic := by
  exact (by decide : ∀ periodic : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ i ≠ periodic ∧ j ≠ periodic ∧
    ∀ k, k ≠ i → k ≠ j → k = periodic) periodic

/-- Uniform positive filling of a sufficiently large three-box with one
side a common multiple of all palette sides in its direction. -/
theorem TwoAxisCondition.exists_periodicAxisBoxTiling_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ B : HalfOpenLatticeBox 3, (∀ i, (cutoff : ℤ) ≤ B.upper i - B.lower i) →
      (∃ i, (M : ℤ) ∣ B.upper i - B.lower i) → FiniteRegionTiling P B.finsetCells := by
  classical
  have hf (k : Fin 3) :
      ∃ cutoff : ℕ, ∀ B : HalfOpenLatticeBox 3, (∀ i, (cutoff : ℤ) ≤ B.upper i - B.lower i) →
        (M : ℤ) ∣ B.upper k - B.lower k → FiniteRegionTiling P B.finsetCells := by
    obtain ⟨i, j, hij, _, _, haxes⟩ := two_complementary_axes_three k
    obtain ⟨c, hc⟩ := hP.exists_twoAxisBandTiling_threshold hij
    refine ⟨c, fun B hB hk => hc B (hB i) (hB j) (fun t => ?_) (fun R hR t hti htj => ?_)⟩
    · exact sub_nonneg.mp ((Int.natCast_nonneg c).trans (hB t))
    · have he := haxes t hti htj
      subst t
      have hd : (R k : ℤ) ∣ (M : ℤ) := by exact_mod_cast hM R hR k
      exact hd.trans hk
  let threshold (k : Fin 3) := (hf k).choose
  refine ⟨Finset.univ.sup threshold, ?_⟩
  rintro B hB ⟨k, hk⟩
  exact (hf k).choose_spec B
    (fun j => (Int.ofNat_le.mpr (Finset.le_sup (f := threshold) (Finset.mem_univ k))).trans (hB j))
    hk

private theorem finiteRegionTiling_empty_normal_slab {d : ℕ} {P : Finset (Box d)}
    (B : HalfOpenLatticeBox d) (i : Fin d) (hB : B.upper i - B.lower i = 0) :
    FiniteRegionTiling P B.finsetCells := by
  have he : B.finsetCells = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hi := (B.mem_finsetCells_iff u).mp hu i
    omega
  rw [he]
  exact FiniteRegionTiling.empty P

private theorem finiteRegionTiling_shell_with_periodic_side {P : Finset (Box 3)}
    (M cutoff : ℕ)
    (hfill : ∀ B : HalfOpenLatticeBox 3, (∀ i, (cutoff : ℤ) ≤ B.upper i - B.lower i) →
      (∃ i, (M : ℤ) ∣ B.upper i - B.lower i) → FiniteRegionTiling P B.finsetCells)
    (outer inner : HalfOpenLatticeBox 3) (hnested : inner.IsNestedIn outer)
    (hout : ∀ i, (cutoff : ℤ) ≤ outer.upper i - outer.lower i)
    (hin : ∀ i, (cutoff : ℤ) ≤ inner.upper i - inner.lower i)
    (hgap : ∀ i b, let B := shellSlab outer inner i b
      B.upper i - B.lower i = 0 ∨ ((cutoff : ℤ) ≤ B.upper i - B.lower i ∧
        ∃ j, (M : ℤ) ∣ B.upper j - B.lower j)) :
    FiniteRegionTiling P (outer.finsetCells \ inner.finsetCells) := by
  apply finiteRegionTiling_shell_of_slabs hnested
  intro i b
  rcases hgap i b with hz | ⟨hi, hd⟩
  · exact finiteRegionTiling_empty_normal_slab _ i hz
  · apply hfill _ ?_ hd
    intro j
    by_cases hj : j = i
    · subst j
      exact hi
    · rw [shellSlab_transverse_width outer inner hj b]
      split
      · exact hin j
      · exact hout j

/-- A neutral hole with a periodic side can be surrounded positively
when the outer rectangle has a different periodic side. Nonzero
endpoint gaps and both boxes' side lengths have a uniform minimum. -/
theorem TwoAxisCondition.exists_neutral_shell_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ cutoff : ℕ, ∀ (outer inner : HalfOpenLatticeBox 3), inner.IsNestedIn outer →
      (∀ i, (cutoff : ℤ) ≤ outer.upper i - outer.lower i) →
      (∀ i, (cutoff : ℤ) ≤ inner.upper i - inner.lower i) →
      (∀ i, inner.lower i - outer.lower i = 0 ∨ (cutoff : ℤ) ≤ inner.lower i - outer.lower i) →
      (∀ i, outer.upper i - inner.upper i = 0 ∨ (cutoff : ℤ) ≤ outer.upper i - inner.upper i) →
      (∃ i j : Fin 3, i ≠ j ∧ (M : ℤ) ∣ inner.upper i - inner.lower i ∧
        (M : ℤ) ∣ outer.upper j - outer.lower j) →
      FiniteRegionTiling P (outer.finsetCells \ inner.finsetCells) := by
  obtain ⟨cutoff, hfill⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  refine ⟨cutoff, fun outer inner hnested hout hin hlo hhi ⟨i, j, hij, hdi, hdj⟩ => ?_⟩
  let mid := outer.axisSlab i (inner.lower i) (inner.upper i)
  have hmi : mid.lower i = inner.lower i ∧ mid.upper i = inner.upper i := by
    simp [mid, HalfOpenLatticeBox.axisSlab]
  have hmo (k : Fin 3) (hk : k ≠ i) : mid.lower k = outer.lower k ∧ mid.upper k = outer.upper k := by
    simp [mid, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hk]
  have hmid : mid.IsNestedIn outer := by
    intro k
    by_cases hk : k = i
    · subst k
      rw [hmi.1, hmi.2]
      exact hnested i
    · rw [(hmo k hk).1, (hmo k hk).2]
      obtain ⟨h₁, h₂, h₃⟩ := hnested k
      exact ⟨le_rfl, h₁.trans (h₂.trans h₃), le_rfl⟩
  have hinner : inner.IsNestedIn mid := by
    intro k
    by_cases hk : k = i
    · subst k
      rw [hmi.1, hmi.2]
      exact ⟨le_rfl, (hnested i).2.1, le_rfl⟩
    · rw [(hmo k hk).1, (hmo k hk).2]
      exact hnested k
  have hwidth (k : Fin 3) : (cutoff : ℤ) ≤ mid.upper k - mid.lower k := by
    by_cases hk : k = i
    · subst k
      rw [hmi.1, hmi.2]
      exact hin i
    · rw [(hmo k hk).1, (hmo k hk).2]
      exact hout k
  have hOuter : FiniteRegionTiling P (outer.finsetCells \ mid.finsetCells) := by
    apply finiteRegionTiling_shell_with_periodic_side M cutoff hfill outer mid hmid hout hwidth
    intro k b
    dsimp only
    rw [shellSlab_normal_width]
    by_cases hk : k = i
    · subst k
      have hp : (M : ℤ) ∣ (shellSlab outer mid i b).upper j - (shellSlab outer mid i b).lower j := by
        rw [shellSlab_transverse_width outer mid hij.symm b, (hmo j hij.symm).1, (hmo j hij.symm).2]
        split <;> exact hdj
      have hfat :
          (if b then outer.upper i - mid.upper i else mid.lower i - outer.lower i) = 0 ∨
            (cutoff : ℤ) ≤ (if b then outer.upper i - mid.upper i else mid.lower i - outer.lower i) := by
        rw [hmi.1, hmi.2]
        cases b
        · exact hlo i
        · exact hhi i
      exact hfat.imp id (fun h => ⟨h, j, hp⟩)
    · left
      rw [(hmo k hk).1, (hmo k hk).2]
      simp
  have hInner : FiniteRegionTiling P (mid.finsetCells \ inner.finsetCells) := by
    apply finiteRegionTiling_shell_with_periodic_side M cutoff hfill mid inner hinner hwidth hin
    intro k b
    dsimp only
    rw [shellSlab_normal_width]
    by_cases hk : k = i
    · subst k
      left
      rw [hmi.1, hmi.2]
      simp
    · have hp : (M : ℤ) ∣ (shellSlab mid inner k b).upper i - (shellSlab mid inner k b).lower i := by
        rw [shellSlab_transverse_width mid inner (Ne.symm hk) b, hmi.1, hmi.2]
        split <;> exact hdi
      have hfat :
          (if b then mid.upper k - inner.upper k else inner.lower k - mid.lower k) = 0 ∨
            (cutoff : ℤ) ≤ (if b then mid.upper k - inner.upper k else inner.lower k - mid.lower k) := by
        rw [(hmo k hk).1, (hmo k hk).2]
        cases b
        · exact hlo k
        · exact hhi k
      exact hfat.imp id (fun h => ⟨h, i, hp⟩)
  exact FiniteRegionTiling.union_shells hinner.finsetCells_subset hmid.finsetCells_subset hOuter hInner

end ContinuousRectangleTilings


