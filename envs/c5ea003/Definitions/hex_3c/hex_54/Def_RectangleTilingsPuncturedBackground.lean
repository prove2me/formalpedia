-- Prove2me | Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
-- name    : RectangleTilingsPuncturedBackground
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:53:39.443483+00:00
-- url     : https://prove2.me/theorems/3c540849-86fd-59b5-9af5-eeb0b312b59e
-- title:
--   RectangleTilingsPuncturedBackground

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
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_95.hex_cd.Def_RectangleTilingsRegularBoxGrid
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7d.hex_7c.Def_RectangleTilingsRegularGrid

/-!
# Thick punctured backgrounds

Fit aligned enclosures around the literal holes. Outside the enclosures
use regular-grid cells. Peel each enclosure along its actual hole
endpoints and retain every nonempty slab.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- Some coordinate separates the two half-open boxes by the given gap. -/
def HalfOpenLatticeBox.SeparatedBy {d : ℕ} (A B : HalfOpenLatticeBox d) (gap : ℤ) : Prop :=
  ∃ i, A.upper i + gap ≤ B.lower i ∨ B.upper i + gap ≤ A.lower i

theorem HalfOpenLatticeBox.SeparatedBy.disjoint_finsetCells {d : ℕ}
    {A B : HalfOpenLatticeBox d} {gap : ℤ} (h : A.SeparatedBy B gap) (hg : 0 ≤ gap) :
    Disjoint A.finsetCells B.finsetCells := by
  obtain ⟨i, hab | hba⟩ := h
  all_goals
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have ha := (A.mem_finsetCells_iff u).mp hu i
    have hb := (B.mem_finsetCells_iff u).mp hv i
    omega

theorem shell_tiling_of_thick_margins {d C : ℕ} {P : Finset (Box d)}
    (hfill : ∀ B : HalfOpenLatticeBox d, (∀ i, (C : ℤ) ≤ B.upper i - B.lower i) →
      FiniteRegionTiling P B.finsetCells)
    {A H : HalfOpenLatticeBox d} (hnest : H.IsNestedIn A)
    (hA : ∀ i, (C : ℤ) ≤ A.upper i - A.lower i)
    (hH : ∀ i, (C : ℤ) ≤ H.upper i - H.lower i)
    (hlo : ∀ i, H.lower i - A.lower i = 0 ∨ (C : ℤ) ≤ H.lower i - A.lower i)
    (hhi : ∀ i, A.upper i - H.upper i = 0 ∨ (C : ℤ) ≤ A.upper i - H.upper i) :
    FiniteRegionTiling P (A.finsetCells \ H.finsetCells) := by
  apply finiteRegionTiling_shell_of_slabs hnest
  intro i b
  have hnormal :
      (shellSlab A H i b).upper i - (shellSlab A H i b).lower i = 0 ∨
        (C : ℤ) ≤ (shellSlab A H i b).upper i - (shellSlab A H i b).lower i := by
    rw [shellSlab_normal_width]
    cases b
    · exact hlo i
    · exact hhi i
  rcases hnormal with hz | hn
  · have he : (shellSlab A H i b).finsetCells = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hi := ((shellSlab A H i b).mem_finsetCells_iff u).mp hu i
      omega
    rw [he]
    exact FiniteRegionTiling.empty P
  · apply hfill
    intro j
    by_cases hj : j = i
    · subst j
      exact hn
    · rw [shellSlab_transverse_width A H hj]
      split
      · exact hH j
      · exact hA j

/-- Fill aligned enclosure shells and join them to the enclosure exterior. -/
theorem finiteRegionTiling_punctures_of_enclosures {d : ℕ} {P : Finset (Box d)} {ι : Type*}
    (S : Finset (Site d)) (T : Finset ι) (E H : ι → Finset (Site d))
    (hES : ∀ t ∈ T, E t ⊆ S) (hHE : ∀ t ∈ T, H t ⊆ E t)
    (hsep : (T : Set ι).PairwiseDisjoint E)
    (houter : FiniteRegionTiling P (S \ T.biUnion E))
    (hshell : ∀ t ∈ T, FiniteRegionTiling P (E t \ H t)) :
    FiniteRegionTiling P (S \ T.biUnion H) := by
  classical
  have hT : FiniteRegionTiling P (T.biUnion fun t => E t \ H t) := by
    apply FiniteRegionTiling.biUnion _ _ ?_ hshell
    intro t ht s hs hts
    apply Finset.disjoint_left.mpr
    intro u hut hus
    exact Finset.disjoint_left.mp (hsep ht hs hts)
      (Finset.mem_sdiff.mp hut).1 (Finset.mem_sdiff.mp hus).1
  have hd : Disjoint (S \ T.biUnion E) (T.biUnion fun t => E t \ H t) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    obtain ⟨t, ht, hut⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_sdiff.mp hu).2 (Finset.mem_biUnion.mpr ⟨t, ht, (Finset.mem_sdiff.mp hut).1⟩)
  have hc : (S \ T.biUnion E) ∪ (T.biUnion fun t => E t \ H t) = S \ T.biUnion H := by
    ext u
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_biUnion]
    constructor
    · rintro (⟨hu, hno⟩ | ⟨t, ht, hut, hn⟩)
      · exact ⟨hu, fun ⟨s, hs, hus⟩ => hno ⟨s, hs, hHE s hs hus⟩⟩
      · refine ⟨hES t ht hut, fun ⟨s, hs, hus⟩ => ?_⟩
        by_cases he : t = s
        · subst s
          exact hn hus
        · exact Finset.disjoint_left.mp (hsep ht hs he) hut (hHE s hs hus)
    · rintro ⟨hu, hno⟩
      by_cases he : ∃ t ∈ T, u ∈ E t
      · obtain ⟨t, ht, hut⟩ := he
        exact Or.inr ⟨t, ht, hut, fun hn => hno ⟨t, ht, hn⟩⟩
      · exact Or.inl ⟨hu, he⟩
  rw [← hc]
  exact houter.union hT hd

/-- A regular enclosure for each thick puncture, with clipped boundary contacts
and at most three mesh steps of outward expansion per endpoint. -/
theorem exists_regularPunctureEnclosures {d C : ℕ} {ι : Type*} (hC : 0 < C)
    (B : HalfOpenLatticeBox d) (T : Finset ι) (H : ι → HalfOpenLatticeBox d)
    (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i)
    (hH : ∀ t ∈ T, (H t).IsNestedIn B)
    (hlo : ∀ t ∈ T, ∀ i, (H t).lower i = B.lower i ∨ (C : ℤ) ≤ (H t).lower i - B.lower i)
    (hhi : ∀ t ∈ T, ∀ i, (H t).upper i = B.upper i ∨ (C : ℤ) ≤ B.upper i - (H t).upper i)
    (hsep : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → (H t).SeparatedBy (H s) (6 * (C : ℤ))) :
    ∃ lo hi : ι → Fin d → ℕ,
      (∀ t i, lo t i ≤ regularBoxWidth B i / C) ∧
      (∀ t i, hi t i ≤ regularBoxWidth B i / C) ∧
      let E := fun t => regularBoxEnclosure B C (lo t) (hi t)
      (∀ t ∈ T, (H t).IsNestedIn (E t)) ∧
      (∀ t ∈ T, ∀ i, (H t).lower i - (E t).lower i = 0 ∨
        (C : ℤ) ≤ (H t).lower i - (E t).lower i) ∧
      (∀ t ∈ T, ∀ i, (E t).upper i - (H t).upper i = 0 ∨
        (C : ℤ) ≤ (E t).upper i - (H t).upper i) ∧
      (T : Set ι).PairwiseDisjoint (fun t => (E t).finsetCells) := by
  classical
  let cut (i : Fin d) := regularIntervalCut (B.lower i) (regularBoxWidth B i) C
  have hlen (i : Fin d) : B.lower i + (regularBoxWidth B i : ℤ) = B.upper i := by
    rw [regularBoxWidth_cast B C hB i]
    omega
  have hlo' (t : ι) (i : Fin d) : ∃ k ≤ regularBoxWidth B i / C, t ∈ T →
      ((H t).lower i - cut i k = 0 ∨ (C : ℤ) ≤ (H t).lower i - cut i k) ∧
        (H t).lower i - cut i k ≤ 3 * (C : ℤ) := by
    by_cases ht : t ∈ T
    · have hU : (H t).lower i ≤ B.lower i + (regularBoxWidth B i : ℤ) := by
        rw [hlen i]
        exact (hH t ht i).2.1.trans (hH t ht i).2.2
      obtain ⟨k, hk, hcut⟩ := exists_regularLowerCut _ _ _ hC (regularBoxWidth_ge B C hB i)
        _ hU (hlo t ht i)
      refine ⟨k, hk, fun _ => ?_⟩
      rcases hcut with ⟨_, he⟩ | hgap
      · change cut i k = (H t).lower i at he
        rw [he, sub_self]
        exact ⟨Or.inl rfl, by positivity⟩
      · exact ⟨Or.inr hgap.1, hgap.2⟩
    · exact ⟨0, Nat.zero_le _, fun h => (ht h).elim⟩
  have hhi' (t : ι) (i : Fin d) : ∃ k ≤ regularBoxWidth B i / C, t ∈ T →
      (cut i k - (H t).upper i = 0 ∨ (C : ℤ) ≤ cut i k - (H t).upper i) ∧
        cut i k - (H t).upper i ≤ 3 * (C : ℤ) := by
    by_cases ht : t ∈ T
    · have hU := (hH t ht i).1.trans (hH t ht i).2.1
      have hgap := hhi t ht i
      rw [← hlen i] at hgap
      obtain ⟨k, hk, hcut⟩ := exists_regularUpperCut _ _ _ hC (regularBoxWidth_ge B C hB i)
        _ hU hgap
      refine ⟨k, hk, fun _ => ?_⟩
      rcases hcut with ⟨_, he⟩ | hg
      · change cut i k = (H t).upper i at he
        rw [he, sub_self]
        exact ⟨Or.inl rfl, by positivity⟩
      · exact ⟨Or.inr hg.1, hg.2⟩
    · exact ⟨0, Nat.zero_le _, fun h => (ht h).elim⟩
  choose lo hlole hlg using hlo'
  choose hi hhile hhg using hhi'
  let E (t : ι) := regularBoxEnclosure B C (lo t) (hi t)
  have hnest (t : ι) (ht : t ∈ T) : (H t).IsNestedIn (E t) := by
    intro i
    have hl := (hlg t i ht).1
    have hh := (hhg t i ht).1
    change cut i (lo t i) ≤ (H t).lower i ∧
      (H t).lower i ≤ (H t).upper i ∧ (H t).upper i ≤ cut i (hi t i)
    refine ⟨?_, (hH t ht i).2.1, ?_⟩
    · rcases hl with h | h <;> omega
    · rcases hh with h | h <;> omega
  refine ⟨lo, hi, hlole, hhile, hnest, (fun t ht i => (hlg t i ht).1),
    (fun t ht i => (hhg t i ht).1), ?_⟩
  intro t ht s hs hne
  apply HalfOpenLatticeBox.SeparatedBy.disjoint_finsetCells (gap := 0) _ le_rfl
  obtain ⟨i, hts | hst⟩ := hsep t ht s hs hne
  · refine ⟨i, Or.inl ?_⟩
    change cut i (hi t i) + 0 ≤ cut i (lo s i)
    have hh := (hhg t i ht).2
    have hl := (hlg s i hs).2
    omega
  · refine ⟨i, Or.inr ?_⟩
    change cut i (hi s i) + 0 ≤ cut i (lo t i)
    have hh := (hhg s i hs).2
    have hl := (hlg t i ht).2
    omega

/-- Tile an actual box with thick rectangular punctures, using only
positive tilings of individual sufficiently thick ordinary boxes.
Boundary contact on any face is permitted. -/
theorem finiteRegionTiling_rectangularPuncturedBackground {d C : ℕ} {P : Finset (Box d)}
    {ι : Type*} (hC : 0 < C)
    (hfill : ∀ B : HalfOpenLatticeBox d, (∀ i, (C : ℤ) ≤ B.upper i - B.lower i) →
      FiniteRegionTiling P B.finsetCells)
    (B : HalfOpenLatticeBox d) (T : Finset ι) (H : ι → HalfOpenLatticeBox d)
    (hB : ∀ i, (C : ℤ) ≤ B.upper i - B.lower i)
    (hH : ∀ t ∈ T, (H t).IsNestedIn B)
    (hthick : ∀ t ∈ T, ∀ i, (C : ℤ) ≤ (H t).upper i - (H t).lower i)
    (hlo : ∀ t ∈ T, ∀ i, (H t).lower i = B.lower i ∨ (C : ℤ) ≤ (H t).lower i - B.lower i)
    (hhi : ∀ t ∈ T, ∀ i, (H t).upper i = B.upper i ∨ (C : ℤ) ≤ B.upper i - (H t).upper i)
    (hsep : ∀ t ∈ T, ∀ s ∈ T, t ≠ s → (H t).SeparatedBy (H s) (6 * (C : ℤ))) :
    FiniteRegionTiling P (B.finsetCells \ T.biUnion fun t => (H t).finsetCells) := by
  obtain ⟨lo, hi, hlole, hhile, hnest, hlg, hhg, hdisj⟩ :=
    exists_regularPunctureEnclosures hC B T H hB hH hlo hhi hsep
  let E (t : ι) := regularBoxEnclosure B C (lo t) (hi t)
  apply finiteRegionTiling_punctures_of_enclosures (E := fun t => (E t).finsetCells)
  · intro t _
    exact regularBoxEnclosure_subset B C hC hB (lo t) (hi t) (hlole t) (hhile t)
  · intro t ht u hu
    apply ((E t).mem_finsetCells_iff u).mpr
    intro i
    have hs := hnest t ht i
    have hm := ((H t).mem_finsetCells_iff u).mp hu i
    exact ⟨hs.1.trans hm.1, hm.2.trans_le hs.2.2⟩
  · exact hdisj
  · apply finiteRegionTiling_regularBackground B C hC hB T lo hi
      (fun t _ => hlole t) (fun t _ => hhile t)
    intro k _
    exact hfill _ (fun i => (regularBoxCell_width B C hC k i).1)
  · intro t ht
    apply shell_tiling_of_thick_margins hfill (hnest t ht) _ (hthick t ht)
      (hlg t ht) (hhg t ht)
    intro i
    have hs := hnest t ht i
    have hti := hthick t ht i
    omega

/-- Every sufficiently thick rectangle tiles by the palette projected
along the first coordinate. -/
theorem TwoAxisCondition.exists_tailBoxTiling_threshold_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) :
    ∃ C : ℕ, 0 < C ∧ ∀ D : HalfOpenLatticeBox 2,
      (∀ i, (C : ℤ) ≤ D.upper i - D.lower i) → FiniteRegionTiling (tailPalette P) D.finsetCells := by
  have hproj : TwoAxisCondition (tailPalette P) := by
    intro i j hij p q hp hq
    obtain ⟨R, hR, hnp, hnq⟩ := hP i.succ j.succ (fun he => hij (Fin.succ_injective _ he)) p q hp hq
    exact ⟨tailBox R, Finset.mem_image_of_mem tailBox hR, hnp, hnq⟩
  obtain ⟨cutoff, hfill⟩ := hproj.exists_twoAxisBandTiling_threshold (show (0 : Fin 2) ≠ 1 by decide)
  let C := max cutoff 1
  have hC : 0 < C := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  refine ⟨C, hC, fun D hD => ?_⟩
  have hb (i : Fin 2) : (cutoff : ℤ) ≤ D.upper i - D.lower i :=
    (Int.ofNat_le.mpr (le_max_left _ _)).trans (hD i)
  apply hfill D (hb 0) (hb 1)
  · intro i
    exact sub_nonneg.mp ((Int.natCast_nonneg C).trans (hD i))
  · intro _ _ i hi hj
    fin_cases i
    · exact (hi rfl).elim
    · exact (hj rfl).elim

/-- A thick planar background admits a uniform positive projected tiling,
and the original palette fills its prism at any period-divisible height. -/
theorem TwoAxisCondition.exists_periodicPuncturedBackground_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, (R 0 : ℕ) ∣ M) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (B : HalfOpenLatticeBox 2) (T : Finset ι)
      (H : ι → HalfOpenLatticeBox 2),
      (∀ i, (C : ℤ) ≤ B.upper i - B.lower i) →
      (∀ t ∈ T, (H t).IsNestedIn B) →
      (∀ t ∈ T, ∀ i, (C : ℤ) ≤ (H t).upper i - (H t).lower i) →
      (∀ t ∈ T, ∀ i, (H t).lower i = B.lower i ∨ (C : ℤ) ≤ (H t).lower i - B.lower i) →
      (∀ t ∈ T, ∀ i, (H t).upper i = B.upper i ∨ (C : ℤ) ≤ B.upper i - (H t).upper i) →
      (∀ t ∈ T, ∀ s ∈ T, t ≠ s → (H t).SeparatedBy (H s) (6 * (C : ℤ))) →
      ∀ (a : ℤ) (L : ℕ), M ∣ L →
        FiniteRegionTiling P (tailPrismCells a L (B.finsetCells \ T.biUnion fun t => (H t).finsetCells)) := by
  obtain ⟨C, hC, hfill⟩ := hP.exists_tailBoxTiling_threshold_three
  refine ⟨C, hC, fun B T H hB hH hthick hlo hhi hsep a L hL => ?_⟩
  apply FiniteRegionTiling.tailPrism (Finset.Subset.rfl) a L (fun R hR => (hM R hR).trans hL)
  exact finiteRegionTiling_rectangularPuncturedBackground hC hfill B T H hB hH hthick hlo hhi hsep

end ContinuousRectangleTilings


