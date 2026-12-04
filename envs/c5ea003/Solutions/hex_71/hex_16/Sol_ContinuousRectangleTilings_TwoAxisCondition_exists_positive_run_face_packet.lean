-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_positive_run_face_packet
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:53:21.271525+00:00
-- url     : https://prove2.me/submissions/208bc91a-3742-49fb-bd7d-d98519815e80

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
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
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Definitions.hex_83.hex_fa.Def_RectangleTilingsPositiveFaceCharges
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_03.hex_7b.Def_RectangleTilingsFiniteChargeCatalogue
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry

/-!
# Positive tiling and packet lifting through a literal interval

An original preimage is selected once per projected tile type. Extruded
carriers tile by copies of that same original, and extrusion preserves
disjointness and all finite covers exactly.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators







































theorem extrudedRegion_filter_deleteAxis (i : Fin 4) (a : ℤ) (L : ℕ)
    (F : Finset (Site 3)) (p : Site 3 → Prop) [DecidablePred p] :
    (extrudedRegion i a L F).filter (fun u => p (Fin.removeNth i u)) =
      extrudedRegion i a L (F.filter p) := by
  classical
  ext u
  rw [Finset.mem_filter, mem_extrudedRegion i a L F u,
    mem_extrudedRegion i a L (F.filter p) u, Finset.mem_filter]
  aesop

/-- The two literal transverse face halves are preserved separately. -/
theorem projectedExtrusionChargeMap_faceHalf (P : Finset (Box 4))
    (i : Fin 4) (a : ℤ) (L : ℕ) (hL : ∀ S ∈ P, (S i : ℕ) ∣ L)
    (F : Finset (Site 3)) (j : Fin 3) (positive : Bool) :
    projectedExtrusionChargeMap P i a L hL
        (finiteRegionCharge (deleteAxisPalette P i)
          (F.filter (fun u => if positive then 0 ≤ u j else u j < 0))) =
      finiteRegionCharge P ((extrudedRegion i a L F).filter
        (fun u => if positive then 0 ≤ u (i.succAbove j) else u (i.succAbove j) < 0)) := by
  have hf := extrudedRegion_filter_deleteAxis i a L F
    (fun u => if positive then 0 ≤ u j else u j < 0)
  change (extrudedRegion i a L F).filter
      (fun u => if positive then 0 ≤ u (i.succAbove j) else u (i.succAbove j) < 0) =
    extrudedRegion i a L (F.filter (fun u => if positive then 0 ≤ u j else u j < 0)) at hf
  rw [hf]
  exact projectedExtrusionChargeMap_finiteRegion P i a L hL _



end ContinuousRectangleTilings

end

/-!
# Positive three-dimensional charge packets at a single face

The sum of a full period of transverse translates is zero in the
three-dimensional quotient. Thus the negative of a face generator is
the sum of its remaining phase translates. The resulting packet can use
only positive original-grid carriers at the specified cut.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators































theorem TwoAxisCondition.exists_separated_positive_face_packet {P : Finset (Box 3)}
    (hP : TwoAxisCondition P) (axes : Fin 3 ≃ Fin 3)
    (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ i : Fin 3, (R i : ℕ) ∣ M) (c : RectangleChargeRing P) :
    ∃ m : ℕ, ∀ (origin : Site 3) (gap : ℕ),
      ∃ (tile : Fin m → ↥P) (B : Fin m → HalfOpenLatticeBox 3),
        let extent : ℤ := ((a * M : ℕ) : ℤ)
        let pitch : ℤ := extent + (M : ℤ) + (gap : ℤ)
        (Pairwise fun k l => Disjoint (B k).cells (B l).cells) ∧
        (∀ k j, (a : ℤ) ≤ (B k).upper j - (B k).lower j ∧
          ((tile k).val j : ℤ) ∣ (B k).upper j - (B k).lower j) ∧
        (∀ k, -extent ≤ (B k).lower (axes 0) ∧
          (B k).lower (axes 0) ≤ -(a : ℤ) ∧
          (a : ℤ) ≤ (B k).upper (axes 0) ∧ (B k).upper (axes 0) ≤ extent) ∧
        (∀ k j, j ≠ axes 0 →
          origin j + (k.val : ℤ) * pitch ≤ (B k).lower j ∧
          (B k).upper j + (gap : ℤ) ≤ origin j + ((k.val : ℤ) + 1) * pitch) ∧
        (∀ k, FiniteRegionTiling P (B k).finsetCells) ∧
        (∑ k, faceSideCharge P (axes 0) false (B k).finsetCells) = c ∧
        (∑ k, faceSideCharge P (axes 0) true (B k).finsetCells) = -c := by
  obtain ⟨m, h⟩ := hP.exists_separated_positive_face_grid_packet axes M a hMpos ha haM hM c
  refine ⟨m, fun origin gap => ?_⟩
  obtain ⟨tile, B, hd, hw, hnormal, hlane, htile, hp, hn, _, _⟩ := h origin gap
  exact ⟨tile, B, hd, hw, hnormal, hlane, htile, hp, hn⟩

end ContinuousRectangleTilings

/-!
# Positive face packets on literal four-dimensional runs

The projected packet has a fixed count before the normal run length or
its lane positions are chosen. Its original-grid carriers lift through the
literal interval, preserving each face-half charge.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem faceSideCharge_biUnion {d : ℕ} {ι : Type*} (P : Finset (Box d)) (i : Fin d)
    (positive : Bool) (s : Finset ι) (U : ι → Finset (Site d))
    (h : (s : Set ι).PairwiseDisjoint U) :
    faceSideCharge P i positive (s.biUnion U) = ∑ k ∈ s, faceSideCharge P i positive (U k) := by
  classical
  let p (u : Site d) := if positive then 0 ≤ u i else u i < 0
  have he : (s.biUnion U).filter p = s.biUnion (fun k => (U k).filter p) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    aesop
  have hd : (s : Set ι).PairwiseDisjoint (fun k => (U k).filter p) := by
    intro a ha b hb hne
    exact (h ha hb hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold faceSideCharge finiteRegionCharge
  change (∑ u ∈ (s.biUnion U).filter p, _) = ∑ k ∈ s, ∑ u ∈ (U k).filter p, _
  rw [he, Finset.sum_biUnion hd]

/-- For any projected face weight, obtain disjoint four-dimensional
original-grid rods crossing the specified face. Their long interval
and their two face-half charges are exact. -/
theorem TwoAxisCondition.exists_positive_run_face_packet_p2mProof_26471eaa0dde {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) (axes : Fin 3 ≃ Fin 3)
    (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P i)) :
    ∃ m : ℕ, ∀ (origin : Site 3) (gap : ℕ) (start : ℤ) (L : ℕ) (hML : M ∣ L),
      ∃ (tile : Fin m → ↥P) (B : Fin m → HalfOpenLatticeBox 4),
        let extent : ℤ := ((a * M : ℕ) : ℤ)
        let pitch : ℤ := extent + (M : ℤ) + (gap : ℤ)
        let U := (Finset.univ : Finset (Fin m)).biUnion (fun k => (B k).finsetCells)
        let Φ := projectedRunChargeMap P i M (fun R hR => hM R hR i) start L hML
        (Pairwise fun k l => Disjoint (B k).cells (B l).cells) ∧
        (∀ k, (B k).lower i = start ∧ (B k).upper i = start + (L : ℤ)) ∧
        (∀ k j, ((tile k).val j : ℤ) ∣ (B k).upper j - (B k).lower j) ∧
        (∀ k j, (a : ℤ) ≤ (B k).upper (i.succAbove j) - (B k).lower (i.succAbove j)) ∧
        (∀ k, -extent ≤ (B k).lower (i.succAbove (axes 0)) ∧
          (B k).lower (i.succAbove (axes 0)) ≤ -(a : ℤ) ∧
          (a : ℤ) ≤ (B k).upper (i.succAbove (axes 0)) ∧
          (B k).upper (i.succAbove (axes 0)) ≤ extent) ∧
        (∀ k j, j ≠ axes 0 →
          origin j + (k.val : ℤ) * pitch ≤ (B k).lower (i.succAbove j) ∧
          (B k).upper (i.succAbove j) + (gap : ℤ) ≤ origin j + ((k.val : ℤ) + 1) * pitch) ∧
        FiniteRegionTiling P U ∧
        faceSideCharge P (i.succAbove (axes 0)) false U = Φ c ∧
        faceSideCharge P (i.succAbove (axes 0)) true U = -(Φ c) := by
  classical
  let Q := ContinuousRectangleTilings.deleteAxisPalette P i
  have hQ : TwoAxisCondition Q := hP.deleteAxisPalette i
  have hMQ : ∀ R ∈ Q, ∀ j : Fin 3, (R j : ℕ) ∣ M := by
    intro R hR j
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (i.succAbove j)
  obtain ⟨m, hpacket⟩ := hQ.exists_separated_positive_face_packet axes M a hMpos ha haM hMQ c
  refine ⟨m, fun origin gap start L hML => ?_⟩
  obtain ⟨R, C, hdisj, hgrid, hface, hlane, htile, hneg, hpos⟩ := hpacket origin gap
  let B (k : Fin m) := extrudedBox i start L (C k)
  let tile (k : Fin m) : ↥P := originalOfProjected P i (R k)
  let U := (Finset.univ : Finset (Fin m)).biUnion (fun k => (B k).finsetCells)
  have hL (S : Box 4) (hS : S ∈ P) : (S i : ℕ) ∣ L := (hM S hS i).trans hML
  have hBox (k : Fin m) : (B k).finsetCells = extrudedRegion i start L (C k).finsetCells :=
    (extrudedRegion_box i start L (C k)).symm
  have hdisjC : Pairwise fun k l => Disjoint (C k).finsetCells (C l).finsetCells := by
    intro k l hkl
    apply Finset.disjoint_left.mpr
    intro u hu hv
    exact Set.disjoint_left.mp (hdisj hkl)
      (((C k).mem_finsetCells_iff u).mp hu) (((C l).mem_finsetCells_iff u).mp hv)
  have hdisjB : Pairwise fun k l => Disjoint (B k).finsetCells (B l).finsetCells := by
    intro k l hkl
    rw [hBox k, hBox l]
    exact extrudedRegion_disjoint i start L (hdisjC hkl)
  have hdisjU : (↑(Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
      (fun k => (B k).finsetCells) := fun _ _ _ _ hne => hdisjB hne
  have hfinite : FiniteRegionTiling P U := by
    apply FiniteRegionTiling.biUnion _ _ hdisjU
    intro k hk
    rw [hBox]
    exact (htile k).extruded i start L hL
  have hhalf (positive : Bool) (k : Fin m) :
      faceSideCharge P (i.succAbove (axes 0)) positive (B k).finsetCells =
        projectedExtrusionChargeMap P i start L hL
          (faceSideCharge Q (axes 0) positive (C k).finsetCells) := by
    rw [hBox]
    exact (projectedExtrusionChargeMap_faceHalf P i start L hL (C k).finsetCells (axes 0) positive).symm
  refine ⟨tile, B, ?_, ?_, ?_, ?_, ?_, ?_, hfinite, ?_, ?_⟩
  · intro k l hkl
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact Finset.disjoint_left.mp (hdisjB hkl)
      (((B k).mem_finsetCells_iff u).mpr hu) (((B l).mem_finsetCells_iff u).mpr hv)
  · intro k
    simp [B, extrudedBox]
  · intro k j
    obtain he | ⟨j', he⟩ := Fin.eq_self_or_eq_succAbove i j
    · subst j
      have hd : ((tile k).val i : ℤ) ∣ (L : ℤ) := by exact_mod_cast hL _ (tile k).property
      simpa [B, extrudedBox] using hd
    · subst j
      have hp := congrFun (originalOfProjected_projection P i (R k)) j'
      change (tile k).val (i.succAbove j') = (R k).val j' at hp
      simpa [B, extrudedBox, hp] using (hgrid k j').2
  · intro k j
    simpa [B, extrudedBox] using (hgrid k j).1
  · intro k
    simpa [B, extrudedBox] using hface k
  · intro k j hj
    simpa [B, extrudedBox] using hlane k j hj
  · rw [faceSideCharge_biUnion P _ false _ _ hdisjU]
    simp_rw [hhalf]
    rw [← map_sum, hneg]
    rfl
  · rw [faceSideCharge_biUnion P _ true _ _ hdisjU]
    simp_rw [hhalf]
    rw [← map_sum, hpos, map_neg]
    rfl

end ContinuousRectangleTilings

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_positive_run_face_packet_p2mProof_26471eaa0dde := @ContinuousRectangleTilings.TwoAxisCondition.exists_positive_run_face_packet_p2mProof_26471eaa0dde
