-- Prove2me | Definitions.hex_ac.hex_7c.Def_RectangleTilingsDenseOutwardWorkspace
-- name    : RectangleTilingsDenseOutwardWorkspace
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:34:02.891844+00:00
-- url     : https://prove2.me/theorems/ac7cd516-38ef-563f-8319-29e24c1d0f54
-- title:
--   RectangleTilingsDenseOutwardWorkspace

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Definitions.hex_ef.hex_ba.Def_RectangleTilingsDenseTransportLeg
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_8a.hex_b1.Def_RectangleTilingsSparseDetourStages
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_41.hex_ed.Def_RectangleTilingsAmbientDenseMotion
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Select an outward dense extraction inside a fixed protected workspace. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.SeparatedBy.subbox_left {d : ℕ} {A B O : HalfOpenLatticeBox d} {g : ℤ}
    (h : B.SeparatedBy O g) (hn : A.IsNestedIn B) : A.SeparatedBy O g := by
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨i, Or.inl (by have h := (hn i).2.2; omega)⟩
  · exact ⟨i, Or.inr (hi.trans (hn i).1)⟩

theorem HalfOpenLatticeBox.SeparatedBy.lower_gap {d : ℕ} {B O : HalfOpenLatticeBox d} {g h : ℤ}
    (hs : B.SeparatedBy O g) (hh : h ≤ g) : B.SeparatedBy O h := by
  obtain ⟨i, hi | hi⟩ := hs
  · exact ⟨i, Or.inl (by omega)⟩
  · exact ⟨i, Or.inr (by omega)⟩

namespace SparseDetourStages

theorem StageGeometry.replace_carrier {ι : Type} {C : ℕ} {base A B : HalfOpenLatticeBox 2}
    {T : Finset ι} {O : ι → HalfOpenLatticeBox 2}
    (h : StageGeometry C base T O B) (hn : A.IsNestedIn base)
    (hl : ∀ i, A.lower i = base.lower i ∨ (C : ℤ) ≤ A.lower i - base.lower i)
    (hu : ∀ i, A.upper i = base.upper i ∨ (C : ℤ) ≤ base.upper i - A.upper i)
    (hs : ∀ t ∈ T, A.SeparatedBy (O t) (6 * (C : ℤ))) :
    StageGeometry C base T O A := by
  refine ⟨h.baseThick, ?_, h.stationaryThick, ?_, ?_, ?_⟩
  · intro tag ht
    cases tag
    · exact hn
    · exact h.nested _ ht
  · intro tag ht i
    cases tag
    · exact hl i
    · exact h.lowerGap _ ht i
  · intro tag ht i
    cases tag
    · exact hu i
    · exact h.upperGap _ ht i
  · intro t ht u hu hne
    cases t with
    | none =>
      cases u with
      | none => exact (hne rfl).elim
      | some j => exact hs j (by simpa [holeTags] using hu)
    | some i =>
      cases u with
      | none =>
        obtain ⟨j, hj | hj⟩ := hs i (by simpa [holeTags] using ht)
        · exact ⟨j, Or.inr hj⟩
        · exact ⟨j, Or.inl hj⟩
      | some j => exact h.separated (some i) ht (some j) hu hne

end SparseDetourStages

namespace TypedParticle

open SparseDetours SparseDetourStages

def denseOutwardWorkspace (B : HalfOpenLatticeBox 2) (axis : Fin 2) (a S M : ℕ) :
    HalfOpenLatticeBox 2 :=
  B.axisSlab axis (B.lower axis) (B.upper axis + (max a S : ℕ) + (a : ℤ) + (M : ℤ))

/-- All selected extensions fit inside the same protected carrier.
The endpoint clears the old carrier and every foreign obstacle. -/
theorem exists_denseOutwardWorkspace {ι : Type} (C a S M g : ℕ) (ha : 0 < a) (hM : 0 < M)
    (base B : HalfOpenLatticeBox 2) (T : Finset ι) (O : ι → HalfOpenLatticeBox 2)
    (p : Site 2) (axis : Fin 2)
    (hB : StageGeometry C base T O B) (hp : (square a p).IsNestedIn B)
    (hCg : 6 * C ≤ g) (hgS : g ≤ S)
    (hOut : (denseOutwardWorkspace B axis a S M).upper axis + (g : ℤ) ≤ base.upper axis)
    (hSide : ∀ i ≠ axis, base.lower i + (g : ℤ) ≤ B.lower i ∧ B.upper i + (g : ℤ) ≤ base.upper i)
    (hProtected : ∀ t ∈ T, (denseOutwardWorkspace B axis a S M).SeparatedBy (O t) (S : ℤ)) :
    ∃ D : ℕ, M ∣ D ∧
      let q := p + Pi.single axis (D : ℤ)
      let E := B.axisSlab axis (B.lower axis) (q axis + (a : ℤ))
      B.upper axis + (S : ℤ) ≤ q axis ∧
      (a : ℤ) ≤ q axis + (a : ℤ) - B.upper axis ∧ StageGeometry C base T O E ∧
      BoundaryMargin a g base q ∧ (square a q).SeparatedBy B (S : ℤ) ∧
      (∀ t ∈ T, (square a q).SeparatedBy (O t) (S : ℤ)) := by
  obtain ⟨D, hD, hqiso, hthick, hfar⟩ := exists_denseExtraction_displacement M a S hM
    (show p axis ≤ p axis + (a : ℤ) from le_add_of_nonneg_right (Int.natCast_nonneg _))
    (show p axis + (a : ℤ) ≤ B.upper axis from (hp axis).2.2)
  let q := p + Pi.single axis (D : ℤ)
  let E := B.axisSlab axis (B.lower axis) (q axis + (a : ℤ))
  let Q := denseOutwardWorkspace B axis a S M
  have hnormal : q axis = p axis + (D : ℤ) := by simp [q]
  have hother (i : Fin 2) (hi : i ≠ axis) : q i = p i := by simp [q, Pi.single_eq_of_ne hi]
  have hIso : B.upper axis + (S : ℤ) ≤ q axis := by rwa [hnormal]
  have hThick : (a : ℤ) ≤ q axis + (a : ℤ) - B.upper axis := by rw [hnormal]; omega
  have hUpper : q axis + (a : ℤ) ≤ Q.upper axis := by
    change q axis + (a : ℤ) ≤ (denseOutwardWorkspace B axis a S M).upper axis
    simp [denseOutwardWorkspace, HalfOpenLatticeBox.axisSlab, hnormal]
    omega
  have hb : B.IsNestedIn base := hB.nested none (by simp [holeTags])
  have hCg' : (C : ℤ) ≤ g := Int.ofNat_le.mpr (by omega)
  have hSg' : (g : ℤ) ≤ S := Int.ofNat_le.mpr hgS
  have hCS : 6 * (C : ℤ) ≤ (S : ℤ) := by exact_mod_cast hCg.trans hgS
  have hqSpace : q axis + (a : ℤ) + (g : ℤ) ≤ base.upper axis := by
    have hh : Q.upper axis + (g : ℤ) ≤ base.upper axis := hOut
    omega
  have hELo : E.lower = B.lower := by
    unfold E
    simp [HalfOpenLatticeBox.axisSlab]
  have hEUp (i : Fin 2) (hi : i ≠ axis) : E.upper i = B.upper i := by
    simp [E, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hi]
  have hEUpAxis : E.upper axis = q axis + (a : ℤ) := by simp [E, HalfOpenLatticeBox.axisSlab]
  have hENested : E.IsNestedIn base := by
    intro i
    rw [hELo]
    by_cases hi : i = axis
    · subst i
      rw [hEUpAxis]
      have h := hb axis
      exact ⟨h.1, by omega, by omega⟩
    · rw [hEUp i hi]
      exact hb i
  have hEQ : E.IsNestedIn Q := by
    intro i
    have hQlo : Q.lower i = B.lower i := by simp [Q, denseOutwardWorkspace, HalfOpenLatticeBox.axisSlab]
    rw [hELo, hQlo]
    by_cases hi : i = axis
    · subst i
      rw [hEUpAxis]
      have h := hb axis
      exact ⟨le_rfl, by omega, hUpper⟩
    · rw [hEUp i hi]
      have hQup : Q.upper i = B.upper i := by
        simp [Q, denseOutwardWorkspace, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hi]
      rw [hQup]
      exact ⟨le_rfl, (hb i).2.1, le_rfl⟩
  have hFit : (square a q).IsNestedIn E := by
    intro i
    rw [hELo]
    by_cases hi : i = axis
    · subst i
      rw [hEUpAxis]
      change B.lower axis ≤ q axis ∧ q axis ≤ q axis + (a : ℤ) ∧
        q axis + (a : ℤ) ≤ q axis + (a : ℤ)
      have h := hb axis
      exact ⟨by omega, by omega, le_rfl⟩
    · rw [hEUp i hi]
      simpa only [square, hother i hi] using hp i
  have hgapsL (i : Fin 2) := hB.lowerGap none (by simp [holeTags]) i
  have hCL (i : Fin 2) : E.lower i = base.lower i ∨ (C : ℤ) ≤ E.lower i - base.lower i := by
    rw [hELo]
    exact hgapsL i
  have hCU (i : Fin 2) : E.upper i = base.upper i ∨ (C : ℤ) ≤ base.upper i - E.upper i := by
    by_cases hi : i = axis
    · subst i
      rw [hEUpAxis]
      exact Or.inr (by omega)
    · rw [hEUp i hi]
      exact hB.upperGap none (by simp [holeTags]) i
  have hEGeom := hB.replace_carrier hENested hCL hCU
    (fun t ht => ((hProtected t ht).subbox_left hEQ).lower_gap hCS)
  have hMargin : BoundaryMargin a g base q := by
    intro i
    by_cases hi : i = axis
    · subst i
      have h := hb axis
      exact ⟨by omega, hqSpace⟩
    · have hup := hp i
      have hside := hSide i hi
      rw [hother i hi]
      have hu := hup.2.2
      change p i + (a : ℤ) ≤ B.upper i at hu
      exact ⟨hside.1.trans hup.1, by omega⟩
  exact ⟨D, hD, hIso, hThick, hEGeom, hMargin, ⟨axis, Or.inr hIso⟩,
    fun t ht => ((hProtected t ht).subbox_left hEQ).subbox_left hFit⟩

end TypedParticle

end ContinuousRectangleTilings


