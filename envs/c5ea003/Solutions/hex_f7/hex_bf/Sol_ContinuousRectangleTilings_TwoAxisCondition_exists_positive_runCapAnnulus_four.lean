-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positive_runCapAnnulus_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:58:37.378028+00:00
-- url     : https://prove2.me/submissions/eeb23f03-e874-4184-b72b-92c6ca5d445b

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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus

/-! Restore the protected annulus around an entire all-period run wrapper
through a cap of arbitrary fat height. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000

noncomputable section

namespace ContinuousRectangleTilings

private theorem extruded_shell_of_slabs {P : Finset (Box 4)} (movie : Fin 4)
    (start : ℤ) (height : ℕ) (outer inner : HalfOpenLatticeBox 3)
    (hNested : inner.IsNestedIn outer)
    (hSlab : ∀ i b, FiniteRegionTiling P (extrudedRegion movie start height
      (shellSlab outer inner i b).finsetCells)) :
    FiniteRegionTiling P (extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells)) := by
  classical
  rw [← shellSlabs_finsetCells hNested, extrudedRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro p _ q _ hpq
    exact extrudedRegion_disjoint _ _ _ (shellSlabs_pairwiseDisjoint hNested (Set.mem_univ p) (Set.mem_univ q) hpq)
  · rintro ⟨i, b⟩ _
    exact hSlab i b

private theorem tile_extruded_twoPeriodicBox {P : Finset (Box 4)} {M : ℕ+} {cutoff : ℕ}
    (fill : ∀ B : HalfOpenLatticeBox 4, (∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j) →
      (∃ i j, i ≠ j ∧ (M : ℤ) ∣ B.upper i - B.lower i ∧
        (M : ℤ) ∣ B.upper j - B.lower j) → FiniteRegionTiling P B.finsetCells)
    (movie : Fin 4) (start : ℤ) (height : ℕ) (hHeight : cutoff ≤ height)
    (B : HalfOpenLatticeBox 3) (hFat : ∀ j, (cutoff : ℤ) ≤ B.upper j - B.lower j)
    (i j : Fin 3) (hij : i ≠ j)
    (hi : (M : ℤ) ∣ B.upper i - B.lower i) (hj : (M : ℤ) ∣ B.upper j - B.lower j) :
    FiniteRegionTiling P (extrudedRegion movie start height B.finsetCells) := by
  rw [extrudedRegion_box]
  apply fill
  · intro k
    obtain rfl | ⟨q, rfl⟩ := Fin.eq_self_or_eq_succAbove movie k
    · simpa only [extrudedBox_normal_lower, extrudedBox_normal_upper, add_sub_cancel_left] using
        Int.ofNat_le.mpr hHeight
    · simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hFat q
  · exact ⟨movie.succAbove i, movie.succAbove j, fun h => hij (Fin.succAbove_right_injective h),
      by simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hi,
      by simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using hj⟩

/-- The outer run enclosure may have a nonperiodic normal length.
Its two transverse lengths are periodic. The inner run wrapper stays
literal and has three periodic base lengths. -/
theorem TwoAxisCondition.exists_positive_runCapAnnulus_four_p2mProof_2d95b10dd0f7 {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) :
    ∃ cutoff : ℕ, ∀ (movie : Fin 4) (start : ℤ) (height : ℕ) (normal : Fin 3)
      (outer inner : HalfOpenLatticeBox 3),
      cutoff ≤ height → inner.IsNestedIn outer →
      (∀ i, (cutoff : ℤ) ≤ inner.upper i - inner.lower i) →
      (∀ i, inner.lower i - outer.lower i = 0 ∨ (cutoff : ℤ) ≤ inner.lower i - outer.lower i) →
      (∀ i, outer.upper i - inner.upper i = 0 ∨ (cutoff : ℤ) ≤ outer.upper i - inner.upper i) →
      (∀ i, (M : ℤ) ∣ inner.upper i - inner.lower i) →
      (∀ i ≠ normal, (M : ℤ) ∣ outer.upper i - outer.lower i) →
      FiniteRegionTiling P (extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells)) := by
  obtain ⟨cutoff, fill⟩ := exists_twoPeriodicBoxTiling_threshold_four hP M hM
  refine ⟨cutoff, ?_⟩
  intro movie start height normal outer inner hHeight hNested hin hLo hHi hIPer hOPer
  let middle := outer.axisSlab normal (inner.lower normal) (inner.upper normal)
  have hSame : middle.lower normal = inner.lower normal ∧ middle.upper normal = inner.upper normal := by
    simp [middle, HalfOpenLatticeBox.axisSlab]
  have hOther (j : Fin 3) (hj : j ≠ normal) :
      middle.lower j = outer.lower j ∧ middle.upper j = outer.upper j := by
    simp [middle, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]
  have hMid : middle.IsNestedIn outer := by
    intro j
    rcases eq_or_ne j normal with rfl | hj
    · rw [hSame.1, hSame.2]
      exact hNested _
    · rw [(hOther j hj).1, (hOther j hj).2]
      exact ⟨le_rfl, (hNested j).1.trans ((hNested j).2.1.trans (hNested j).2.2), le_rfl⟩
  have hInner : inner.IsNestedIn middle := by
    intro j
    rcases eq_or_ne j normal with rfl | hj
    · rw [hSame.1, hSame.2]
      exact ⟨le_rfl, (hNested _).2.1, le_rfl⟩
    · rw [(hOther j hj).1, (hOther j hj).2]
      exact hNested j
  have hOuterFat (j : Fin 3) : (cutoff : ℤ) ≤ outer.upper j - outer.lower j := by
    obtain ⟨hl, _, hu⟩ := hNested j
    have hf := hin j
    omega
  have hMidFat (j : Fin 3) : (cutoff : ℤ) ≤ middle.upper j - middle.lower j := by
    rcases eq_or_ne j normal with rfl | hj
    · rw [hSame.1, hSame.2]
      exact hin _
    · rw [(hOther j hj).1, (hOther j hj).2]
      exact hOuterFat _
  have hMidPer (j : Fin 3) : (M : ℤ) ∣ middle.upper j - middle.lower j := by
    rcases eq_or_ne j normal with rfl | hj
    · rw [hSame.1, hSame.2]
      exact hIPer _
    · rw [(hOther j hj).1, (hOther j hj).2]
      exact hOPer j hj
  have complement (k : Fin 3) : ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k :=
    (by decide : ∀ k : Fin 3, ∃ i j : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k) k
  have shell {E F : HalfOpenLatticeBox 3} (hEF : F.IsNestedIn E)
      (hE : ∀ j, (cutoff : ℤ) ≤ E.upper j - E.lower j)
      (hF : ∀ j, (cutoff : ℤ) ≤ F.upper j - F.lower j)
      (hFit : ∀ k b, let S := shellSlab E F k b
        S.upper k - S.lower k = 0 ∨ ((cutoff : ℤ) ≤ S.upper k - S.lower k ∧
          ∀ j ≠ k, (M : ℤ) ∣ S.upper j - S.lower j)) :
      FiniteRegionTiling P (extrudedRegion movie start height (E.finsetCells \ F.finsetCells)) := by
    apply extruded_shell_of_slabs movie start height E F hEF
    intro k b
    let S := shellSlab E F k b
    rcases hFit k b with hz | ⟨hf, hp⟩
    · have he : S.finsetCells = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro u hu
        have h := (S.mem_finsetCells_iff u).mp hu k
        change S.upper k - S.lower k = 0 at hz
        omega
      change FiniteRegionTiling P (extrudedRegion movie start height S.finsetCells)
      rw [he]
      simpa [extrudedRegion] using FiniteRegionTiling.empty P
    · obtain ⟨i, j, hij, hik, hjk⟩ := complement k
      apply tile_extruded_twoPeriodicBox fill movie start height hHeight S ?_ i j hij (hp i hik) (hp j hjk)
      intro t
      rcases eq_or_ne t k with rfl | ht
      · exact hf
      · change (cutoff : ℤ) ≤ (shellSlab E F k b).upper t - (shellSlab E F k b).lower t
        rw [shellSlab_transverse_width E F ht b]
        split
        · exact hF t
        · exact hE t
  have hOutside := shell hMid hOuterFat hMidFat (by
    intro k b
    dsimp only
    rw [shellSlab_normal_width]
    rcases eq_or_ne k normal with rfl | hk
    · rw [hSame.1, hSame.2]
      let width := if b then outer.upper k - inner.upper k else inner.lower k - outer.lower k
      have h : width = 0 ∨ (cutoff : ℤ) ≤ width := by
        cases b
        · exact hLo k
        · exact hHi k
      exact h.imp id (fun hh => ⟨hh, fun j hj => by
        rw [shellSlab_transverse_width outer middle hj _, (hOther j hj).1, (hOther j hj).2]
        split <;> exact hOPer j hj⟩)
    · left
      rw [(hOther k hk).1, (hOther k hk).2]
      split <;> exact sub_self _)
  have hInside := shell hInner hMidFat hin (by
    intro k b
    dsimp only
    rw [shellSlab_normal_width]
    rcases eq_or_ne k normal with rfl | hk
    · left
      rw [hSame.1, hSame.2]
      split <;> exact sub_self _
    · rw [(hOther k hk).1, (hOther k hk).2]
      let width := if b then outer.upper k - inner.upper k else inner.lower k - outer.lower k
      have h : width = 0 ∨ (cutoff : ℤ) ≤ width := by
        cases b
        · exact hLo k
        · exact hHi k
      exact h.imp id (fun hh => ⟨hh, fun j hj => by
        rw [shellSlab_transverse_width middle inner hj _]
        split
        · exact hIPer j
        · exact hMidPer j⟩))
  have he : extrudedRegion movie start height (outer.finsetCells \ inner.finsetCells) =
      (extrudedRegion movie start height (outer.finsetCells \ middle.finsetCells)) ∪
        (extrudedRegion movie start height (middle.finsetCells \ inner.finsetCells)) := by
    ext u
    have h₁ : movie.removeNth u ∈ inner.finsetCells → movie.removeNth u ∈ middle.finsetCells :=
      fun h => hInner.finsetCells_subset h
    have h₂ : movie.removeNth u ∈ middle.finsetCells → movie.removeNth u ∈ outer.finsetCells :=
      fun h => hMid.finsetCells_subset h
    simp only [mem_extrudedRegion, Finset.mem_union, Finset.mem_sdiff] at *
    apply Iff.intro <;> tauto
  rw [he]
  apply hOutside.union hInside
  apply extrudedRegion_disjoint
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_sdiff.mp hv).1

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positive_runCapAnnulus_four_p2mProof_2d95b10dd0f7 := @ContinuousRectangleTilings.TwoAxisCondition.exists_positive_runCapAnnulus_four_p2mProof_2d95b10dd0f7
