-- Prove2me | Definitions.hex_26.hex_e2.Def_RectangleTilingsContactFamilyPassive
-- name    : RectangleTilingsContactFamilyPassive
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T07:43:13.675966+00:00
-- url     : https://prove2.me/theorems/26e2c77e-1f05-5bf1-b595-70a0e9b3cd3d
-- title:
--   RectangleTilingsContactFamilyPassive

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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.Sort
import Definitions.hex_5f.hex_93.Def_RectangleTilingsPassiveCarrierTransfer
import Definitions.hex_9c.hex_93.Def_RectangleTilingsContactFamilyMovies
import Definitions.hex_24.hex_cd.Def_RectangleTilingsSparseDetours
import Definitions.hex_77.hex_a3.Def_RectangleTilingsRealizedParticleReplacement
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_ac.hex_c7.Def_RectangleTilingsParticleBoundaryStages
import Definitions.hex_15.hex_0a.Def_RectangleTilingsParticleBoundaryRealization
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_f3.hex_9a.Def_RectangleTilingsMultiDenseTransferChain
import Definitions.hex_2f.hex_f6.Def_RectangleTilingsMultiDenseCarrierGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_74.hex_1f.Def_RectangleTilingsSparseParticleBoundaryMotion
import Definitions.hex_b6.hex_32.Def_RectangleTilingsParticleMacroGrid
import Definitions.hex_d3.hex_2b.Def_RectangleTilingsMultiDenseContactGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-! Add each old parked square to the actual finite waiting family. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

namespace ContinuousRectangleTilings.MultiDenseTransferChain

open TypedParticle ParticleBoundaryStages SparseDetours RealizedParticleReplacement

/-- Extend the finite family by literal stationary squares. Their
local movies reserve just their original square and leave its state
unchanged throughout the active family's transfers. -/
def ContactFamilyLayout.withPassive {ι : Type} {P : Finset (Box 3)} {M : ℕ+}
    {a C S B D : ℕ} {base : HalfOpenLatticeBox 2}
    (L : ContactFamilyLayout ι P M a C S B D base) (old : Boundary a) (ha : 0 < a)
    (hOldHeight : ∀ x ∈ old.anchors, old.height x ≤ 2 * (M : ℕ))
    (hOldContact : ∀ x ∈ old.anchors, AmbientContact C base (square a x))
    (hOldSep : ∀ x ∈ old.anchors, ∀ y ∈ old.anchors, x ≠ y →
      (square a x).SeparatedBy (square a y) (S : ℤ))
    (hClear : ∀ j x, x ∈ old.anchors → (L.work j).SeparatedBy (square a x) (S : ℤ))
    (hB : 1 ≤ B) (hD : 2 * (M : ℕ) ≤ D) :
    ContactFamilyLayout (ι ⊕ ↥old.anchors) P M a C S B D base := by
  classical
  let work := Sum.elim L.work (fun x : ↥old.anchors => square a x.val)
  let tr (j : ι ⊕ ↥old.anchors) : BoundaryTransfer P M (a := a) (work j).finsetCells :=
    match j with
    | .inl j => L.transfer j
    | .inr x => stationarySquareTransfer P M a x.val (old.height x.val)
        (2 * (M : ℕ)) (hOldHeight x.val x.property) (dvd_mul_left _ _)
  let origin := Sum.elim L.origin (fun x : ↥old.anchors => x.val)
  let sizes := Sum.elim L.sizes (fun _ : ↥old.anchors => fun _ => (1 : ℕ+))
  let occupied (j : ι ⊕ ↥old.anchors) : Finset (Offset (sizes j)) :=
    match j with
    | .inl j => L.occupied j
    | .inr _ => Finset.univ
  have hRight {x : ↥old.anchors} {u : Site 2} (hu : u ∈ (tr (.inr x)).sparse.anchors) : u = x.val :=
    Finset.mem_singleton.mp hu
  refine ⟨work, tr, origin, sizes, occupied, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    cases j with
    | inl j => exact L.workContact j
    | inr x => exact hOldContact x.val x.property
  · intro j
    cases j with
    | inl j => exact L.denseContact j
    | inr x =>
      change AmbientContact C base (macroGridBox x.val a (fun _ => 1))
      rw [unit_macro_box]
      exact hOldContact x.val x.property
  · intro j u hu
    cases j with
    | inl j => exact L.parkedContact j u hu
    | inr x => rw [hRight hu]; exact hOldContact x.val x.property
  · rintro (i | x) (j | y) hne
    · exact L.workSeparated i j (fun h => hne (congrArg Sum.inl h))
    · exact hClear i y.val y.property
    · obtain ⟨k, hk⟩ := hClear j x.val x.property
      exact ⟨k, hk.symm⟩
    · exact hOldSep x.val x.property y.val y.property (fun h => hne (congrArg Sum.inr (Subtype.ext h)))
  · intro j
    cases j with
    | inl j => exact L.denseNested j
    | inr x =>
      change (macroGridBox x.val a (fun _ => 1)).IsNestedIn (square a x.val)
      rw [unit_macro_box]
      exact fun k => ⟨le_rfl, le_add_of_nonneg_right (Int.natCast_nonneg _), le_rfl⟩
  · intro j u hu
    cases j with
    | inl j => exact L.parkedNested j u hu
    | inr x =>
      rw [hRight hu]
      exact fun k => ⟨le_rfl, le_add_of_nonneg_right (Int.natCast_nonneg _), le_rfl⟩
  · intro j u hu v hv hn
    cases j with
    | inl j => exact L.parkedSeparated j u hu v hv hn
    | inr x => exact (hn ((hRight hu).trans (hRight hv).symm)).elim
  · intro j
    cases j with
    | inl j => exact L.denseFootprints j
    | inr x =>
      change (Boundary.single a x.val (old.height x.val)).footprints =
        (Finset.univ : Finset (Offset (fun _ : Fin 2 => (1 : ℕ+)))).biUnion
          (fun o => (macroCellBox x.val a o).finsetCells)
      rw [Boundary.single_footprints]
      exact (unit_kept_cells x.val a ha).symm
  · intro j
    cases j with
    | inl j => exact L.parkedCount j
    | inr x =>
      change ({x.val} : Finset (Site 2)).card ≤ B
      simpa only [Finset.card_singleton] using hB
  · intro j u
    cases j with
    | inl j => exact L.heightBound j u
    | inr x => exact ⟨fun _ => hOldHeight x.val x.property, fun _ => hOldHeight x.val x.property⟩
  · intro j
    cases j with
    | inl j => exact L.duration j
    | inr x => exact ⟨le_rfl, hD⟩

/-- Read back the same actual combined boundary using the finite
coproduct index of its protected work rectangles. -/
theorem isFamilyBoundary_append_passive_univ {ι : Type} [Fintype ι] {a : ℕ}
    (ha : 0 < a) (packet : ι → Boundary a) (old new : Boundary a)
    (hNew : IsFamilyBoundary Finset.univ packet new) (hd : Disjoint old.footprints new.footprints) :
    IsFamilyBoundary Finset.univ
      (Sum.elim packet (fun x : ↥old.anchors => Boundary.single a x.val (old.height x.val)))
      (old.append new hd) := by
  classical
  refine ⟨?_, ?_⟩
  · ext u
    change u ∈ old.anchors ∪ new.anchors ↔ _
    constructor
    · intro hu
      rcases Finset.mem_union.mp hu with h | h
      · exact Finset.mem_biUnion.mpr ⟨Sum.inr ⟨u, h⟩, Finset.mem_univ _, Finset.mem_singleton_self _⟩
      · rw [hNew.anchors] at h
        obtain ⟨j, _, hu⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_biUnion.mpr ⟨Sum.inl j, Finset.mem_univ _, hu⟩
    · intro hu
      obtain ⟨j | x, _, hu⟩ := Finset.mem_biUnion.mp hu
      · apply Finset.mem_union_right
        rw [hNew.anchors]
        exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩
      · have he : u = x.val := Finset.mem_singleton.mp hu
        exact Finset.mem_union_left _ (he.symm ▸ x.property)
  · rintro (j | x) _ u hu
    · have hn := hNew.anchors.symm ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩
      have hh : u ∉ old.anchors := fun h => Finset.disjoint_left.mp (old.anchor_disjoint new ha hd) h hn
      change (if u ∈ old.anchors then old.height u else new.height u) = (packet j).height u
      rw [if_neg hh]
      exact hNew.height j (Finset.mem_univ _) u hu
    · have he : u = x.val := Finset.mem_singleton.mp hu
      subst u
      change (if x.val ∈ old.anchors then old.height x.val else new.height x.val) = old.height x.val
      exact if_pos x.property

/-- Collect just the newly parked particles. Cross-carrier separation
is inherited from the original disjoint work regions. -/
theorem ContactFamilyLayout.exists_sparseBoundary {ι : Type} [Fintype ι] {P : Finset (Box 3)}
    {M : ℕ+} {a C S B D : ℕ} {base : HalfOpenLatticeBox 2}
    (L : ContactFamilyLayout ι P M a C S B D base) (ha : 0 < a) :
    ∃ A : Boundary a, IsFamilyBoundary Finset.univ (fun j => (L.transfer j).sparse) A ∧
      A.anchors.card ≤ Fintype.card ι * B ∧
      (∀ p ∈ A.anchors, ∀ q ∈ A.anchors, p ≠ q → (square a p).SeparatedBy (square a q) (S : ℤ)) := by
  classical
  have hsep (i j : ι) (hij : i ≠ j) (p : Site 2) (hp : p ∈ (L.transfer i).sparse.anchors)
      (q : Site 2) (hq : q ∈ (L.transfer j).sparse.anchors) :
      (square a p).SeparatedBy (square a q) (S : ℤ) :=
    separated_subboxes (L.workSeparated i j hij) (L.parkedNested i p hp) (L.parkedNested j q hq)
  have hd : ((Finset.univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun j => (L.transfer j).sparse.footprints) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q, hq, hy⟩ := Finset.mem_biUnion.mp hy
    exact Finset.disjoint_left.mp ((hsep i j hij p hp q hq).disjoint_finsetCells (by positivity)) hx hy
  obtain ⟨A, hA⟩ := exists_familyBoundary ha Finset.univ (fun j => (L.transfer j).sparse) hd
  refine ⟨A, hA, ?_, ?_⟩
  · rw [hA.anchors, ← Finset.card_univ (α := ι)]
    apply Finset.card_biUnion_le_card_mul
    exact fun j _ => L.parkedCount j
  · intro p hp q hq hne
    rw [hA.anchors] at hp hq
    obtain ⟨i, _, hp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j, _, hq⟩ := Finset.mem_biUnion.mp hq
    rcases eq_or_ne i j with rfl | hij
    · exact L.parkedSeparated i p hp q hq hne
    · exact hsep i j hij p hp q hq

end ContinuousRectangleTilings.MultiDenseTransferChain


