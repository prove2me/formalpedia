-- Prove2me | Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
-- name    : RectangleTilingsTailStrips
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:52:41.409485+00:00
-- url     : https://prove2.me/theorems/2e3bca01-5c60-5416-9864-76668fd997c5
-- title:
--   RectangleTilingsTailStrips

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
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Positive strips from a lower-dimensional tiling

A tiling of a transverse rectangle by the projected palette lifts
through any literal first-coordinate interval divisible by every
selected original first side.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

def tailBox {n : ℕ} (R : Box (n + 1)) : Box n := fun j => R j.succ

def tailPalette {n : ℕ} (Q : Finset (Box (n + 1))) : Finset (Box n) :=
  Q.image tailBox

def tailLatticeBox {n : ℕ} (B : HalfOpenLatticeBox (n + 1)) : HalfOpenLatticeBox n :=
  ⟨fun j => B.lower j.succ, fun j => B.upper j.succ⟩

def tailPrismBox {n : ℕ} (a : ℤ) (L : ℕ) (B : HalfOpenLatticeBox n) :
    HalfOpenLatticeBox (n + 1) :=
  ⟨Fin.cons (α := fun _ : Fin (n + 1) => ℤ) a B.lower,
    Fin.cons (α := fun _ : Fin (n + 1) => ℤ) (a + (L : ℤ)) B.upper⟩

noncomputable def tailPrismCells {n : ℕ} (a : ℤ) (L : ℕ)
    (U : Finset (Site n)) : Finset (Site (n + 1)) :=
  ((Finset.Ico a (a + (L : ℤ))).product U).image (fun p =>
    Fin.cons (α := fun _ : Fin (n + 1) => ℤ) p.1 p.2)

theorem mem_tailPrismCells {n : ℕ} (a : ℤ) (L : ℕ) (U : Finset (Site n)) (u : Site (n + 1)) :
    u ∈ tailPrismCells a L U ↔ a ≤ u 0 ∧ u 0 < a + (L : ℤ) ∧ (fun j => u j.succ) ∈ U := by
  unfold tailPrismCells
  constructor
  · intro hu
    obtain ⟨⟨t, w⟩, hp, rfl⟩ := Finset.mem_image.mp hu
    have ht := Finset.mem_Ico.mp (Finset.mem_product.mp hp).1
    exact ⟨by simpa using ht.1, by simpa using ht.2,
      by simpa using (Finset.mem_product.mp hp).2⟩
  · rintro ⟨h₁, h₂, hw⟩
    refine Finset.mem_image.mpr ⟨(u 0, fun j => u j.succ),
      Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨h₁, h₂⟩, hw⟩, ?_⟩
    funext j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp

theorem tailPrismCells_box {n : ℕ} (a : ℤ) (L : ℕ) (B : HalfOpenLatticeBox n) :
    tailPrismCells a L B.finsetCells = (tailPrismBox a L B).finsetCells := by
  ext u
  rw [mem_tailPrismCells, HalfOpenLatticeBox.mem_finsetCells_iff,
    HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · rintro ⟨h₁, h₂, hu⟩ j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [tailPrismBox] using And.intro h₁ h₂
    · simpa [tailPrismBox] using hu k
  · intro hu
    have h := hu 0
    simp only [tailPrismBox, Fin.cons_zero] at h
    refine ⟨h.1, h.2, fun j => ?_⟩
    simpa [tailPrismBox] using hu j.succ



private theorem tailPrismCells_biUnion {n : ℕ} {ι : Type*} (a : ℤ) (L : ℕ)
    (s : Finset ι) (U : ι → Finset (Site n)) :
    tailPrismCells a L (s.biUnion U) = s.biUnion (fun k => tailPrismCells a L (U k)) := by
  classical
  ext u
  simp only [mem_tailPrismCells, Finset.mem_biUnion]
  aesop

private theorem tailPrismCells_disjoint {n : ℕ} (a : ℤ) (L : ℕ)
    {U V : Finset (Site n)} (h : Disjoint U V) :
    Disjoint (tailPrismCells a L U) (tailPrismCells a L V) := by
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact Finset.disjoint_left.mp h ((mem_tailPrismCells a L U u).mp hu).2.2
    ((mem_tailPrismCells a L V u).mp hv).2.2

/-- A positive transverse tiling lifts using tile preimages in the specified
subpalette, even when two original tiles have the same projection. -/
theorem FiniteRegionTiling.tailPrism {n : ℕ} {P Q : Finset (Box (n + 1))} (hQP : Q ⊆ P)
    (a : ℤ) (L : ℕ) (hL : ∀ R ∈ Q, (R 0 : ℕ) ∣ L)
    {U : Finset (Site n)} (hU : FiniteRegionTiling (tailPalette Q) U) :
    FiniteRegionTiling P (tailPrismCells a L U) := by
  classical
  obtain ⟨T, hdisj, rfl⟩ := hU
  rw [tailPrismCells_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro D hD E hE hne
    exact tailPrismCells_disjoint a L (hdisj hD hE hne)
  · intro D _
    obtain ⟨R, hRQ, hR⟩ := Finset.mem_image.mp D.tile.property
    let R' : ↥P := ⟨R, hQP hRQ⟩
    let C := tailPrismBox a L D.latticeBounds
    have he : tailPrismCells a L D.finsetCells = C.finsetCells := by
      rw [← D.latticeBounds_finsetCells, tailPrismCells_box]
    have hordered (i : Fin (n + 1)) : C.lower i ≤ C.upper i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [C, tailPrismBox]
      · simp [C, tailPrismBox, AnchoredBox.latticeBounds]
    have hdvd (i : Fin (n + 1)) : (R'.val i : ℤ) ∣ C.upper i - C.lower i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · have ht : (R 0 : ℤ) ∣ (L : ℤ) := by exact_mod_cast hL R hRQ
        simpa [C, tailPrismBox, R'] using ht
      · have hside : R j.succ = D.tile.val j := congrFun hR j
        simp [C, tailPrismBox, AnchoredBox.latticeBounds, R', hside]
    rw [he]
    obtain ⟨tiles, _, hd, hc⟩ := exists_multipleGridTiling C R' hordered hdvd
    exact ⟨tiles, hd, hc⟩

end ContinuousRectangleTilings


