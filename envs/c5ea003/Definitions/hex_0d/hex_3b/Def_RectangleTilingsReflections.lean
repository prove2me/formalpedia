-- Prove2me | Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
-- name    : RectangleTilingsReflections
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:53:46.091711+00:00
-- url     : https://prove2.me/theorems/0d3b4afc-9247-5d59-8782-d906b7ce3b7a
-- title:
--   RectangleTilingsReflections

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
import Definitions.hex_2e.hex_3b.Def_RectangleTilingsTailStrips
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion

/-!
# Reflections of original lattice tiles

An axis reflection reverses a half-open integer interval with its two
literal endpoints. It preserves each tile's side vector and gives an
actual positive tiling of the reflected finite region.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

def reflectSite {d : ℕ} (axis : Fin d) (c : ℤ) (u : Site d) : Site d :=
  Function.update u axis (c - 1 - u axis)

theorem reflectSite_involutive {d : ℕ} (axis : Fin d) (c : ℤ) :
    Function.Involutive (reflectSite axis c) := by
  intro u
  funext i
  by_cases h : i = axis
  · subst i
    simp [reflectSite]
  · simp [reflectSite, Function.update_of_ne h]

def reflectSiteEquiv {d : ℕ} (axis : Fin d) (c : ℤ) : Site d ≃ Site d :=
  ⟨reflectSite axis c, reflectSite axis c, reflectSite_involutive axis c, reflectSite_involutive axis c⟩

def HalfOpenLatticeBox.reflect {d : ℕ} (B : HalfOpenLatticeBox d) (axis : Fin d) (c : ℤ) :
    HalfOpenLatticeBox d :=
  ⟨Function.update B.lower axis (c - B.upper axis),
    Function.update B.upper axis (c - B.lower axis)⟩

theorem HalfOpenLatticeBox.reflect_mem_finsetCells_iff {d : ℕ} (B : HalfOpenLatticeBox d)
    (axis : Fin d) (c : ℤ) (u : Site d) :
    reflectSite axis c u ∈ (B.reflect axis c).finsetCells ↔ u ∈ B.finsetCells := by
  simp only [HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h i
    have hi := h i
    by_cases he : i = axis
    · subst i
      simp [reflectSite, HalfOpenLatticeBox.reflect] at hi
      omega
    · simpa [reflectSite, HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hi
  · intro h i
    have hi := h i
    by_cases he : i = axis
    · subst i
      simp [reflectSite, HalfOpenLatticeBox.reflect]
      omega
    · simpa [reflectSite, HalfOpenLatticeBox.reflect, Function.update_of_ne he] using hi

def AnchoredBox.reflect {d : ℕ} {P : Finset (Box d)} (T : AnchoredBox P)
    (axis : Fin d) (c : ℤ) : AnchoredBox P :=
  ⟨T.tile, Function.update T.anchor axis (c - T.anchor axis - (T.tile.val axis : ℤ))⟩

theorem AnchoredBox.reflect_bounds {d : ℕ} {P : Finset (Box d)} (T : AnchoredBox P)
    (axis : Fin d) (c : ℤ) :
    (T.reflect axis c).latticeBounds = T.latticeBounds.reflect axis c := by
  apply HalfOpenLatticeBox.ext <;> funext i <;>
    by_cases h : i = axis
  · subst i
    simp [AnchoredBox.reflect, AnchoredBox.latticeBounds, HalfOpenLatticeBox.reflect]
    ring
  · simp [AnchoredBox.reflect, AnchoredBox.latticeBounds, HalfOpenLatticeBox.reflect,
      Function.update_of_ne h]
  · subst i
    simp [AnchoredBox.reflect, AnchoredBox.latticeBounds, HalfOpenLatticeBox.reflect]
  · simp [AnchoredBox.reflect, AnchoredBox.latticeBounds, HalfOpenLatticeBox.reflect,
      Function.update_of_ne h]

theorem AnchoredBox.reflect_involutive {d : ℕ} {P : Finset (Box d)}
    (axis : Fin d) (c : ℤ) :
    Function.Involutive (fun T : AnchoredBox P => T.reflect axis c) := by
  intro T
  cases T with
  | mk R a =>
    simp only [AnchoredBox.reflect]
    apply congrArg (AnchoredBox.mk R)
    funext i
    by_cases h : i = axis
    · subst i
      simp
      ring
    · simp [Function.update_of_ne h]

theorem AnchoredBox.reflect_mem_finsetCells_iff {d : ℕ} {P : Finset (Box d)}
    (T : AnchoredBox P) (axis : Fin d) (c : ℤ) (u : Site d) :
    reflectSite axis c u ∈ (T.reflect axis c).finsetCells ↔ u ∈ T.finsetCells := by
  rw [← AnchoredBox.latticeBounds_finsetCells, ← AnchoredBox.latticeBounds_finsetCells,
    AnchoredBox.reflect_bounds]
  exact T.latticeBounds.reflect_mem_finsetCells_iff axis c u

def reflectRegion {d : ℕ} (axis : Fin d) (c : ℤ) (U : Finset (Site d)) : Finset (Site d) :=
  U.map (reflectSiteEquiv axis c).toEmbedding

theorem mem_reflectRegion {d : ℕ} (axis : Fin d) (c : ℤ) (U : Finset (Site d)) (u : Site d) :
    u ∈ reflectRegion axis c U ↔ reflectSite axis c u ∈ U := by
  constructor
  · intro hu
    obtain ⟨v, hv, hvu⟩ := Finset.mem_map.mp hu
    change reflectSite axis c v = u at hvu
    rw [← hvu, reflectSite_involutive]
    exact hv
  · intro hu
    exact Finset.mem_map.mpr ⟨reflectSite axis c u, hu, reflectSite_involutive axis c u⟩

theorem reflectRegion_box {d : ℕ} (B : HalfOpenLatticeBox d) (axis : Fin d) (c : ℤ) :
    reflectRegion axis c B.finsetCells = (B.reflect axis c).finsetCells := by
  ext u
  rw [mem_reflectRegion, ← B.reflect_mem_finsetCells_iff axis c (reflectSite axis c u),
    reflectSite_involutive]

theorem reflectRegion_tailPrism {d : ℕ} (axis : Fin d) (c start : ℤ) (H : ℕ)
    (U : Finset (Site d)) :
    reflectRegion axis.succ c (tailPrismCells start H U) =
      tailPrismCells start H (reflectRegion axis c U) := by
  ext u
  rw [mem_reflectRegion, mem_tailPrismCells, mem_tailPrismCells, mem_reflectRegion]
  have hzero : reflectSite axis.succ c u 0 = u 0 := by
    exact Function.update_of_ne (Fin.succ_ne_zero axis).symm _ _
  have htail : (fun j : Fin d => reflectSite axis.succ c u j.succ) =
      reflectSite axis c (fun j => u j.succ) := by
    funext j
    by_cases he : j = axis
    · subst j
      simp [reflectSite]
    · have hne : j.succ ≠ axis.succ := fun h => he (Fin.succ_injective _ h)
      simp [reflectSite, Function.update_of_ne hne, Function.update_of_ne he]
  rw [hzero, htail]

@[simp] theorem reflectRegion_involutive {d : ℕ} (axis : Fin d) (c : ℤ) (U : Finset (Site d)) :
    reflectRegion axis c (reflectRegion axis c U) = U := by
  ext u
  simp only [mem_reflectRegion, reflectSite_involutive axis c u]

theorem reflectRegion_union {d : ℕ} (axis : Fin d) (c : ℤ) (U V : Finset (Site d)) :
    reflectRegion axis c (U ∪ V) = reflectRegion axis c U ∪ reflectRegion axis c V := by
  ext u
  simp only [mem_reflectRegion, Finset.mem_union]

theorem reflectRegion_sdiff {d : ℕ} (axis : Fin d) (c : ℤ) (U V : Finset (Site d)) :
    reflectRegion axis c (U \ V) = reflectRegion axis c U \ reflectRegion axis c V := by
  ext u
  simp only [mem_reflectRegion, Finset.mem_sdiff]

/-- The image tiling uses the same original palette, literally reflected. -/
theorem FiniteRegionTiling.reflect {d : ℕ} {P : Finset (Box d)} {U : Finset (Site d)}
    (hU : FiniteRegionTiling P U) (axis : Fin d) (c : ℤ) :
    FiniteRegionTiling P (reflectRegion axis c U) := by
  classical
  obtain ⟨T, hdist, rfl⟩ := hU
  let f : AnchoredBox P ↪ AnchoredBox P :=
    ⟨fun R => R.reflect axis c, (AnchoredBox.reflect_involutive axis c).injective⟩
  refine ⟨T.map f, ?_, ?_⟩
  · intro A hA B hB hne
    obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have ha : reflectSite axis c u ∈ A'.finsetCells :=
      (A'.reflect_mem_finsetCells_iff axis c (reflectSite axis c u)).mp (by
        rwa [reflectSite_involutive])
    have hb : reflectSite axis c u ∈ B'.finsetCells :=
      (B'.reflect_mem_finsetCells_iff axis c (reflectSite axis c u)).mp (by
        rwa [reflectSite_involutive])
    exact Finset.disjoint_left.mp (hdist hA' hB' (fun he => hne (congrArg f he))) ha hb
  · ext u
    rw [mem_reflectRegion, Finset.mem_biUnion, Finset.mem_biUnion]
    constructor
    · rintro ⟨R, hR, hu⟩
      obtain ⟨R', hR', rfl⟩ := Finset.mem_map.mp hR
      exact ⟨R', hR', (R'.reflect_mem_finsetCells_iff axis c (reflectSite axis c u)).mp (by
        rwa [reflectSite_involutive])⟩
    · rintro ⟨R, hR, hu⟩
      refine ⟨f R, Finset.mem_map.mpr ⟨R, hR, rfl⟩, ?_⟩
      have hu' := (R.reflect_mem_finsetCells_iff axis c (reflectSite axis c u)).mpr hu
      rwa [reflectSite_involutive] at hu'

end ContinuousRectangleTilings


