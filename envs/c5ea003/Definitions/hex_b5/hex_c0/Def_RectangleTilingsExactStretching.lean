-- Prove2me | Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
-- name    : RectangleTilingsExactStretching
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:35:23.131526+00:00
-- url     : https://prove2.me/theorems/b5c0dc19-8713-5935-88d6-6065ec9898d5
-- title:
--   RectangleTilingsExactStretching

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
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Exact fat reconstruction on a centered coordinate mesh

Each compressed unit expands by a fixed positive baseline. Put the two
remaining multiples of the period in the units adjacent to the cut.
The exterior collars then expand at the baseline rate.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

 def centeredMesh (a leftExtra rightExtra t : ℤ) : ℤ :=
  a * t + (if 0 < t then rightExtra else 0) - (if t < 0 then leftExtra else 0)









private theorem exists_mesh_interval (f : ℤ → ℤ) (hf : StrictMono f)
    (a b v : ℤ) (hlo : f a ≤ v) (hhi : v < f b) :
    ∃ u, a ≤ u ∧ u < b ∧ f u ≤ v ∧ v < f (u + 1) := by
  have hab : a < b := hf.lt_iff_lt.mp (hlo.trans_lt hhi)
  let eligible := (Finset.Ico a b).filter (fun u => f u ≤ v)
  have hnonempty : eligible.Nonempty :=
    ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, hab⟩, hlo⟩⟩
  let u := eligible.max' hnonempty
  obtain ⟨hu, huv⟩ := Finset.mem_filter.mp (Finset.max'_mem eligible hnonempty)
  obtain ⟨hua, hub⟩ := Finset.mem_Ico.mp hu
  refine ⟨u, hua, hub, huv, ?_⟩
  by_contra! h
  by_cases hs : u + 1 < b
  · have hmem : u + 1 ∈ eligible :=
      Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hs⟩, h⟩
    have hmax : u + 1 ≤ u := eligible.le_max' _ hmem
    omega
  · have he : u + 1 = b := by omega
    rw [he] at h
    exact (not_le_of_gt hhi) h

 theorem exists_mesh_cell {d : ℕ} (φ : Fin d → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) (B : HalfOpenLatticeBox d)
    {v : Site d} (hv : v ∈ (stretchedLatticeBox φ B).finsetCells) :
    ∃ u : Site d, ∀ i, φ i (u i) ≤ v i ∧ v i < φ i (u i + 1) := by
  classical
  have h (i : Fin d) := (HalfOpenLatticeBox.mem_finsetCells_iff _ v).mp hv i
  choose u hu using fun i => exists_mesh_interval (φ i) (hmono i) (B.lower i) (B.upper i)
    (v i) (h i).1 (h i).2
  exact ⟨u, fun i => (hu i).2.2⟩

 theorem mem_stretched_iff_mem_mesh_cell {d : ℕ} (φ : Fin d → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) (B : HalfOpenLatticeBox d)
    (u v : Site d) (hu : ∀ i, φ i (u i) ≤ v i ∧ v i < φ i (u i + 1)) :
    v ∈ (stretchedLatticeBox φ B).finsetCells ↔ u ∈ B.finsetCells := by
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro hv i
    have hi := hv i
    change φ i (B.lower i) ≤ v i ∧ v i < φ i (B.upper i) at hi
    constructor
    · by_contra! h
      have he := (hmono i).monotone (show u i + 1 ≤ B.lower i by omega)
      exact (not_lt_of_ge hi.1) ((hu i).2.trans_le he)
    · exact (hmono i).lt_iff_lt.mp ((hu i).1.trans_lt hi.2)
  · intro hx i
    change φ i (B.lower i) ≤ v i ∧ v i < φ i (B.upper i)
    exact ⟨((hmono i).monotone (hx i).1).trans (hu i).1,
      (hu i).2.trans_le ((hmono i).monotone (show u i + 1 ≤ B.upper i from (hx i).2))⟩

/-- The stretched unit cells partition the stretch of a literal box,
including when the coordinate mesh has variable intervals. -/
theorem stretchedLatticeBox_gridPartition {d : ℕ} (φ : Fin d → ℤ → ℤ)
    (hmono : ∀ i, StrictMono (φ i)) (B : HalfOpenLatticeBox d) :
    B.finsetCells.biUnion
      (fun u => (stretchedLatticeBox φ (⟨u, fun i => u i + 1⟩ : HalfOpenLatticeBox d)).finsetCells) =
        (stretchedLatticeBox φ B).finsetCells := by
  ext v
  constructor
  · intro hv
    obtain ⟨u, hu, hm⟩ := Finset.mem_biUnion.mp hv
    have hm' := (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hm
    exact (mem_stretched_iff_mem_mesh_cell φ hmono B u v hm').mpr hu
  · intro hv
    obtain ⟨u, hu⟩ := exists_mesh_cell φ hmono B hv
    exact Finset.mem_biUnion.mpr ⟨u, (mem_stretched_iff_mem_mesh_cell φ hmono B u v hu).mp hv,
      (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr hu⟩







end ContinuousRectangleTilings


