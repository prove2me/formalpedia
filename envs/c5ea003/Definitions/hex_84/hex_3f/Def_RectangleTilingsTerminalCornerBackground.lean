-- Prove2me | Definitions.hex_84.hex_3f.Def_RectangleTilingsTerminalCornerBackground
-- name    : RectangleTilingsTerminalCornerBackground
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:55:45.781087+00:00
-- url     : https://prove2.me/theorems/843fdafe-ab61-54ce-ad0b-581a1ff5d98a
-- title:
--   RectangleTilingsTerminalCornerBackground

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Definitions.hex_61.hex_f3.Def_RectangleTilingsAnnularGrid
import Definitions.hex_1c.hex_7d.Def_RectangleTilingsPeriodicCapRoom
import Definitions.hex_78.hex_02.Def_RectangleTilingsTerminalCornerPatch
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_07.hex_e3.Def_RectangleTilingsNeutralShellThree
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The full cap background with carriers attached in its corner rooms. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

private theorem capPrismCells_biUnion' {ι : Type*} (start : ℤ) (height : ℕ)
    (I : Finset ι) (F : ι → Finset (Site 2)) :
    tailPrismCells start height (I.biUnion F) = I.biUnion (fun t => tailPrismCells start height (F t)) := by
  classical
  ext u
  simp only [mem_tailPrismCells, Finset.mem_biUnion]
  constructor
  · rintro ⟨hl, hr, t, ht, hu⟩
    exact ⟨t, ht, hl, hr, hu⟩
  · rintro ⟨t, ht, hl, hr, hu⟩
    exact ⟨hl, hr, t, ht, hu⟩

/-- The residue patch leaves eight shell rectangles. Each carrier
belongs to one of the four corner rooms, which have two periodic sides.
The four other shell rectangles are free and have one periodic side. -/
theorem TwoAxisCondition.exists_terminalCornerBackground_three {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (M : ℕ) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M) :
    ∃ C : ℕ, 0 < C ∧ ∀ {ι : Type} (B Q : HalfOpenLatticeBox 2) (I : Finset ι)
      (H : ι → HalfOpenLatticeBox 2) (mesh : ℕ), C ≤ mesh → M ∣ mesh →
      Q.IsNestedIn B → (∀ j, (mesh : ℤ) ≤ Q.upper j - Q.lower j) →
      (∀ j, (mesh : ℤ) ≤ Q.lower j - B.lower j ∧ (M : ℤ) ∣ Q.lower j - B.lower j) →
      (∀ j, (mesh : ℤ) ≤ B.upper j - Q.upper j ∧ (M : ℤ) ∣ B.upper j - Q.upper j) →
      (∀ t ∈ I, (H t).IsNestedIn B) →
      (∀ t ∈ I, ∀ j, (C : ℤ) ≤ (H t).upper j - (H t).lower j ∧
        (M : ℤ) ∣ (H t).upper j - (H t).lower j) →
      (∀ t ∈ I, ∀ j, (H t).lower j = B.lower j ∨ (mesh : ℤ) ≤ (H t).lower j - B.lower j) →
      (∀ t ∈ I, ∀ j, (H t).upper j = B.upper j ∨ (mesh : ℤ) ≤ B.upper j - (H t).upper j) →
      (∀ t ∈ I, ∀ s ∈ I, t ≠ s → (H t).SeparatedBy (H s) (6 * (mesh : ℤ))) →
      (∀ t ∈ I, ∀ j, (H t).upper j + (mesh : ℤ) ≤ Q.lower j ∨
        Q.upper j + (mesh : ℤ) ≤ (H t).lower j) →
      ∀ (start : ℤ) (height : ℕ), C ≤ height →
        FiniteRegionTiling P (tailPrismCells start height
          (B.finsetCells \ (Q.finsetCells ∪ I.biUnion (fun t => (H t).finsetCells)))) := by
  classical
  obtain ⟨Cr, hRoom⟩ := hP.exists_periodicPuncturedCapRoom_three M hM
  obtain ⟨Cb, hBox⟩ := hP.exists_periodicAxisBoxTiling_threshold_three M hM
  let C := max (max Cr Cb) 1
  have hmR : Cr ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hmB : Cb ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC : 0 < C := lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro ι B Q I H mesh hMesh hDiv hNest hQ hLeft hRight hH hFat hLo hHi hSep hAvoid start height ht
  let R (c : Fin 2 → Option Bool) := annularGridCell B Q c
  let J := annularGridChoices B Q
  let owner (t : ι) (j : Fin 2) : Option Bool :=
    some (decide (Q.upper j + (mesh : ℤ) ≤ (H t).lower j))
  let group (c : Fin 2 → Option Bool) := I.filter (fun t => owner t = c)
  have hmesh : 0 < mesh := hC.trans_le hMesh
  have hm : (0 : ℤ) < mesh := by exact_mod_cast hmesh
  have hRFat (c : Fin 2 → Option Bool) (j : Fin 2) : (mesh : ℤ) ≤ (R c).upper j - (R c).lower j := by
    cases hc : c j with
    | none => simpa [R, annularGridCell, annularGridInterval, hc] using hQ j
    | some side =>
      cases side
      · simpa [R, annularGridCell, annularGridInterval, hc] using (hLeft j).1
      · simpa [R, annularGridCell, annularGridInterval, hc] using (hRight j).1
  have hRPeriod (c : Fin 2 → Option Bool) (j : Fin 2) (hj : c j ≠ none) :
      (M : ℤ) ∣ (R c).upper j - (R c).lower j := by
    cases hc : c j with
    | none => exact (hj hc).elim
    | some side =>
      cases side
      · simpa [R, annularGridCell, annularGridInterval, hc] using (hLeft j).2
      · simpa [R, annularGridCell, annularGridInterval, hc] using (hRight j).2
  have hOwn (t : ι) : owner t ∈ J := by
    apply (mem_annularGridChoices B Q (owner t)).mpr
    exact ⟨fun j => sub_pos.mp (hm.trans_le (hRFat _ j)), ⟨0, by simp [owner]⟩⟩
  have hPlaced (t : ι) (ht : t ∈ I) (j : Fin 2) :
      let A := R (owner t)
      A.lower j ≤ (H t).lower j ∧ (H t).upper j ≤ A.upper j ∧
        ((H t).lower j = A.lower j ∨ (mesh : ℤ) ≤ (H t).lower j - A.lower j) ∧
        ((H t).upper j = A.upper j ∨ (mesh : ℤ) ≤ A.upper j - (H t).upper j) := by
    have hn := hH t ht j
    by_cases he : Q.upper j + (mesh : ℤ) ≤ (H t).lower j
    · dsimp only [R, annularGridCell, owner]
      rw [decide_eq_true he]
      dsimp only [annularGridInterval]
      exact ⟨by omega, hn.2.2, Or.inr (by omega), hHi t ht j⟩
    · have h := (hAvoid t ht j).resolve_right he
      dsimp only [R, annularGridCell, owner]
      rw [decide_eq_false he]
      dsimp only [annularGridInterval]
      exact ⟨hn.1, by omega, hLo t ht j, Or.inr (by omega)⟩
  have hIn (c : Fin 2 → Option Bool) (t : ι) (ht : t ∈ group c) :
      (H t).IsNestedIn (R c) := by
    obtain ⟨htI, rfl⟩ := Finset.mem_filter.mp ht
    intro j
    exact ⟨(hPlaced t htI j).1, (hH t htI j).2.1, (hPlaced t htI j).2.1⟩
  let keep (c : Fin 2 → Option Bool) := (R c).finsetCells \ (group c).biUnion (fun t => (H t).finsetCells)
  have hCover : J.biUnion keep = B.finsetCells \ (Q.finsetCells ∪ I.biUnion (fun t => (H t).finsetCells)) := by
    have hShell : J.biUnion (fun c => (R c).finsetCells) = B.finsetCells \ Q.finsetCells :=
      annularGridCells_cover hNest
    ext u
    constructor
    · intro hu
      obtain ⟨c, hc, hu⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨hr, hNo⟩ := Finset.mem_sdiff.mp hu
      have hb : u ∈ B.finsetCells \ Q.finsetCells := by
        rw [← hShell]
        exact Finset.mem_biUnion.mpr ⟨c, hc, hr⟩
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hb).1, ?_⟩
      intro hbad
      rcases Finset.mem_union.mp hbad with hq | hf
      · exact (Finset.mem_sdiff.mp hb).2 hq
      · obtain ⟨t, ht, hu⟩ := Finset.mem_biUnion.mp hf
        have hg : t ∈ group (owner t) := Finset.mem_filter.mpr ⟨ht, rfl⟩
        have hEq : owner t = c := by
          by_contra hn
          exact Finset.disjoint_left.mp (annularGridCells_pairwiseDisjoint hNest (hOwn t) hc hn)
            ((hIn _ t hg).finsetCells_subset hu) hr
        exact hNo (Finset.mem_biUnion.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, hEq⟩, hu⟩)
    · intro hu
      obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp hu
      have hs : u ∈ J.biUnion (fun c => (R c).finsetCells) := by
        rw [hShell]
        exact Finset.mem_sdiff.mpr ⟨hb, fun hq => hn (Finset.mem_union_left _ hq)⟩
      obtain ⟨c, hc, hu⟩ := Finset.mem_biUnion.mp hs
      refine Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_sdiff.mpr ⟨hu, ?_⟩⟩
      intro hf
      obtain ⟨t, ht, hf⟩ := Finset.mem_biUnion.mp hf
      exact hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, (Finset.mem_filter.mp ht).1, hf⟩))
  rw [← hCover, capPrismCells_biUnion']
  apply FiniteRegionTiling.biUnion
  · intro c hc d hd hne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (annularGridCells_pairwiseDisjoint hNest hc hd hne)
      (Finset.mem_sdiff.mp ((mem_tailPrismCells _ _ _ u).mp hu).2.2).1
      (Finset.mem_sdiff.mp ((mem_tailPrismCells _ _ _ u).mp hv).2.2).1
  · intro c hc
    by_cases hEmpty : group c = ∅
    · have hs : keep c = (R c).finsetCells := by simp [keep, hEmpty]
      rw [hs, tailPrismCells_box]
      obtain ⟨axis, ha⟩ := ((mem_annularGridChoices B Q c).mp hc).2
      apply hBox (tailPrismBox start height (R c))
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa [tailPrismBox] using (Int.ofNat_le.mpr (hmB.trans ht))
        · simpa [tailPrismBox] using ((Int.ofNat_le.mpr (hmB.trans hMesh)).trans (hRFat c k))
      · exact ⟨axis.succ, by simpa [tailPrismBox] using hRPeriod c axis ha⟩
    · obtain ⟨t, ht'⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
      have ho := (Finset.mem_filter.mp ht').2
      have hN (j : Fin 2) : c j ≠ none := by rw [← ho]; simp [owner]
      apply hRoom (R c) (group c) H mesh hmesh (hmR.trans hMesh) hDiv
        (fun j => ⟨hRFat c j, hRPeriod c j (hN j)⟩) (hIn c)
      · intro t' hT j
        have h := hFat t' (Finset.mem_filter.mp hT).1 j
        exact ⟨(Int.ofNat_le.mpr hmR).trans h.1, h.2⟩
      · intro t' hT j
        obtain ⟨hMem, hOwner⟩ := Finset.mem_filter.mp hT
        rw [← hOwner]
        exact (hPlaced t' hMem j).2.2.1
      · intro t' hT j
        obtain ⟨hMem, hOwner⟩ := Finset.mem_filter.mp hT
        rw [← hOwner]
        exact (hPlaced t' hMem j).2.2.2
      · exact fun t' ht' s hs hn => hSep t' (Finset.mem_filter.mp ht').1 s (Finset.mem_filter.mp hs).1 hn
      · exact hmR.trans ht

end ContinuousRectangleTilings


