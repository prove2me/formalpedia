-- Prove2me | solution 1 for ContinuousRectangleTilings.DirectedFacePacket.stretch_inside_longRunExit
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T07:58:40.655481+00:00
-- url     : https://prove2.me/submissions/46d162e1-79ee-47cd-b12b-ba62ebc322d4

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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_67.hex_58.Def_RectangleTilingsContractionFreeRunFrames
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges

/-!
# Admissible stretching and exact charge statements

Unit increments congruent to one preserve interval-length residues and
original-grid divisibility. This preserves original tileability and total
charge. Individual three-dimensional rectangle charges are periodic under
P. In dimension four only mixed two-axis corrections vanish in general;
the annulus argument does not identify a compressed fragment with its stretch.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators











/-- Every original-grid carrier stretches to a positive finite tiling by the
same original tile. Individual fragments need not keep their old charges. -/
theorem exists_stretchedGridTiling {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (φ : Fin d → ℤ → ℤ)
    (hφ : ∀ i, AdmissibleChargeMesh M (φ i)) (hmono : ∀ i, Monotone (φ i))
    (B : HalfOpenLatticeBox d) (hordered : ∀ i, B.lower i ≤ B.upper i)
    (hdvd : ∀ i, (R.val i : ℤ) ∣ B.upper i - B.lower i) :
    ∃ T : Finset (AnchoredBox P), (∀ C ∈ T, C.tile = R) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = (stretchedLatticeBox φ B).finsetCells := by
  apply exists_multipleGridTiling
  · intro i
    exact hmono i (hordered i)
  · intro i
    apply (hφ i).dvd_interval (R.val i : ℤ) (B.lower i) (B.upper i) _ (hdvd i)
    exact_mod_cast hM i









































end ContinuousRectangleTilings

end

/-! Stretch a finite tiled region together with every literal omitted box. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {d : ℕ}





private theorem stretchedUnit_unique {φ : Fin d → ℤ → ℤ} (hφ : ∀ j, StrictMono (φ j))
    {u v z : Site d} (hu : z ∈ (stretchedUnit φ u).finsetCells) (hv : z ∈ (stretchedUnit φ v).finsetCells) :
    u = v := by
  funext j
  have hu' := ((stretchedUnit φ u).mem_finsetCells_iff z).mp hu j
  have hv' := ((stretchedUnit φ v).mem_finsetCells_iff z).mp hv j
  change φ j (u j) ≤ z j ∧ z j < φ j (u j + 1) at hu'
  change φ j (v j) ≤ z j ∧ z j < φ j (v j + 1) at hv'
  rcases lt_trichotomy (u j) (v j) with h | h | h
  · have hm := (hφ j).monotone (show u j + 1 ≤ v j by omega)
    omega
  · exact h
  · have hm := (hφ j).monotone (show v j + 1 ≤ u j by omega)
    omega

theorem stretchFiniteRegion_box (φ : Fin d → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (B : HalfOpenLatticeBox d) :
    stretchFiniteRegion φ B.finsetCells = (stretchedLatticeBox φ B).finsetCells :=
  stretchedLatticeBox_gridPartition φ hφ B

theorem stretchFiniteRegion_mono (φ : Fin d → ℤ → ℤ) :
    Monotone (stretchFiniteRegion φ) := by
  intro U V h u hu
  obtain ⟨v, hv, hu⟩ := Finset.mem_biUnion.mp hu
  exact Finset.mem_biUnion.mpr ⟨v, h hv, hu⟩

theorem stretchFiniteRegion_biUnion {ι : Type*} (φ : Fin d → ℤ → ℤ)
    (I : Finset ι) (U : ι → Finset (Site d)) :
    stretchFiniteRegion φ (I.biUnion U) = I.biUnion (fun i => stretchFiniteRegion φ (U i)) := by
  ext u
  simp only [stretchFiniteRegion, Finset.mem_biUnion]
  exact ⟨fun ⟨v, ⟨i, hi, hv⟩, hu⟩ => ⟨i, hi, v, hv, hu⟩,
    fun ⟨i, hi, v, hv, hu⟩ => ⟨v, ⟨i, hi, hv⟩, hu⟩⟩

theorem stretchFiniteRegion_union (φ : Fin d → ℤ → ℤ) (U V : Finset (Site d)) :
    stretchFiniteRegion φ (U ∪ V) = stretchFiniteRegion φ U ∪ stretchFiniteRegion φ V := by
  ext u
  simp only [stretchFiniteRegion, Finset.mem_union, Finset.mem_biUnion]
  constructor
  · rintro ⟨v, hv | hv, hu⟩
    · exact Or.inl ⟨v, hv, hu⟩
    · exact Or.inr ⟨v, hv, hu⟩
  · rintro (⟨v, hv, hu⟩ | ⟨v, hv, hu⟩)
    · exact ⟨v, Or.inl hv, hu⟩
    · exact ⟨v, Or.inr hv, hu⟩

theorem stretchFiniteRegion_disjoint {φ : Fin d → ℤ → ℤ} (hφ : ∀ j, StrictMono (φ j))
    {U V : Finset (Site d)} (h : Disjoint U V) :
    Disjoint (stretchFiniteRegion φ U) (stretchFiniteRegion φ V) := by
  apply Finset.disjoint_left.mpr
  intro z hz ht
  obtain ⟨u, hu, hzu⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨v, hv, hzv⟩ := Finset.mem_biUnion.mp ht
  have he := stretchedUnit_unique hφ hzu hzv
  exact Finset.disjoint_left.mp h hu (he.symm ▸ hv)

theorem stretchFiniteRegion_sdiff (φ : Fin d → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (U V : Finset (Site d)) :
    stretchFiniteRegion φ (U \ V) = stretchFiniteRegion φ U \ stretchFiniteRegion φ V := by
  ext u
  simp only [stretchFiniteRegion, Finset.mem_biUnion, Finset.mem_sdiff]
  constructor
  · rintro ⟨v, ⟨hv, hn⟩, hu⟩
    refine ⟨⟨v, hv, hu⟩, ?_⟩
    rintro ⟨w, hw, hwu⟩
    exact hn ((stretchedUnit_unique hφ hu hwu).symm ▸ hw)
  · rintro ⟨⟨v, hv, hu⟩, hn⟩
    exact ⟨v, ⟨hv, fun hw => hn ⟨v, hw, hu⟩⟩, hu⟩



theorem FiniteRegionTiling.stretchFiniteRegion {P : Finset (Box d)} {U : Finset (Site d)}
    (h : FiniteRegionTiling P U) (M : ℕ) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M)
    (φ : Fin d → ℤ → ℤ) (hφ : ∀ j, StrictMono (φ j))
    (hPhase : ∀ j, AdmissibleChargeMesh M (φ j)) :
    FiniteRegionTiling P (ContinuousRectangleTilings.stretchFiniteRegion φ U) := by
  classical
  obtain ⟨T, hDisjoint, hCover⟩ := h
  rw [← hCover, stretchFiniteRegion_biUnion]
  apply FiniteRegionTiling.biUnion
  · intro a ha b hb hab
    exact stretchFiniteRegion_disjoint hφ (hDisjoint ha hb hab)
  · intro A _
    have hCells : A.latticeBounds.finsetCells = A.finsetCells := by
      ext u
      rw [HalfOpenLatticeBox.mem_finsetCells_iff, AnchoredBox.mem_finsetCells_iff, A.latticeBounds_cells]
    rw [← hCells, stretchFiniteRegion_box φ hφ]
    have hOrdered (j : Fin d) : A.latticeBounds.lower j ≤ A.latticeBounds.upper j := by
      change A.anchor j ≤ A.anchor j + (A.tile.val j : ℤ)
      exact le_add_of_nonneg_right (Int.natCast_nonneg _)
    have hDvd (j : Fin d) : (A.tile.val j : ℤ) ∣ A.latticeBounds.upper j - A.latticeBounds.lower j := by
      change (A.tile.val j : ℤ) ∣ A.anchor j + (A.tile.val j : ℤ) - A.anchor j
      simp
    obtain ⟨tiles, _, hd, hc⟩ := exists_stretchedGridTiling A.tile M (hM _ A.tile.property) φ hPhase
      (fun j => (hφ j).monotone) A.latticeBounds hOrdered hDvd
    exact ⟨tiles, hd, hc⟩

end ContinuousRectangleTilings

end

/-! Stretching a bounded physical cross-section adds at most its
original width to any literal outgoing fragment. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000

noncomputable section

namespace ContinuousRectangleTilings

theorem stretchedLatticeBox_extrudedBox (i : Fin 4) (φ : Fin 3 → ℤ → ℤ)
    (start : ℤ) (length : ℕ) (B : HalfOpenLatticeBox 3) :
    stretchedLatticeBox (Fin.insertNth (α := fun _ : Fin 4 => ℤ → ℤ) i id φ)
      (extrudedBox i start length B) = extrudedBox i start length (stretchedLatticeBox φ B) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
  · subst j
    simp [stretchedLatticeBox, extrudedBox_normal_lower]
  · simp [stretchedLatticeBox, extrudedBox_transverse_lower]
  · subst j
    simp [stretchedLatticeBox, extrudedBox_normal_upper]
  · simp [stretchedLatticeBox, extrudedBox_transverse_upper]

theorem intervalLength_le_of_strictMono (φ : ℤ → ℤ) (hφ : StrictMono φ) {a b : ℤ} (hab : a ≤ b) :
    b - a ≤ φ b - φ a := by
  apply Int.leInduction (m := a) (motive := fun u _ => u - a ≤ φ u - φ a) ?_ ?_ b hab
  · simp
  · intro u _ ih
    have h := hφ (show u < u + 1 by omega)
    omega

end ContinuousRectangleTilings

namespace ContinuousRectangleTilings.SingleHoleContraction

theorem displacement_bounds {d M minimum : ℕ} {A B : HalfOpenLatticeBox d}
    (C : SingleHoleContraction M minimum A B) (j : Fin d) (t : ℤ) :
    0 ≤ C.stretch j t - t ∧
      C.stretch j t - t ≤ B.upper j - C.hole.upper j := by
  have hLower (x : ℤ) (hx : C.hole.lower j ≤ x) :
      0 ≤ C.stretch j x - x := by
    have h := intervalLength_le_of_strictMono _ (C.increasing j) hx
    rw [C.below j _ le_rfl] at h
    omega
  have hUpper (x : ℤ) (hx : x ≤ C.hole.upper j) :
      C.stretch j x - x ≤ B.upper j - C.hole.upper j := by
    have h := intervalLength_le_of_strictMono _ (C.increasing j) hx
    rw [C.above j _ le_rfl] at h
    omega
  constructor
  · by_cases ht : C.hole.lower j ≤ t
    · exact hLower t ht
    · rw [C.below j _ (le_of_not_ge ht), sub_self]
  · by_cases ht : t ≤ C.hole.upper j
    · exact hUpper t ht
    · rw [C.above j _ (le_of_not_ge ht)]
      omega

theorem stretched_width_le_original {d M minimum : ℕ} {A B : HalfOpenLatticeBox d}
    (C : SingleHoleContraction M minimum A B) (j : Fin d) (a b : ℤ) :
    C.stretch j b - C.stretch j a ≤ b - a + (B.upper j - B.lower j) := by
  have hLo := (C.displacement_bounds j a).1
  have hHi := (C.displacement_bounds j b).2
  have hF : C.hole.lower j = B.lower j := by
    have h := congrArg (fun X : HalfOpenLatticeBox d => X.lower j) C.physical_exact
    change C.stretch j (C.hole.lower j) = B.lower j at h
    rwa [C.below j _ le_rfl] at h
  have hW := (C.hole_width j).1
  omega

end ContinuousRectangleTilings.SingleHoleContraction

end

/-! Exact stretch preserves the protected gaps of an original source
packet, including after extrusion and reversal of the movie direction. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

theorem HalfOpenLatticeBox.SeparatedBy.stretchedLatticeBox
    {d : ℕ} {A B : HalfOpenLatticeBox d} {gap : ℤ}
    (h : A.SeparatedBy B gap) (hGap : 0 ≤ gap)
    (φ : Fin d → ℤ → ℤ) (hMono : ∀ j, StrictMono (φ j)) :
    (stretchedLatticeBox φ A).SeparatedBy (stretchedLatticeBox φ B) gap := by
  obtain ⟨j, hLeft | hRight⟩ := h
  · have h := intervalLength_le_of_strictMono _ (hMono j) (show A.upper j ≤ B.lower j by omega)
    refine ⟨j, Or.inl ?_⟩
    change φ j (A.upper j) + gap ≤ φ j (B.lower j)
    omega
  · have h := intervalLength_le_of_strictMono _ (hMono j) (show B.upper j ≤ A.lower j by omega)
    refine ⟨j, Or.inr ?_⟩
    change φ j (B.upper j) + gap ≤ φ j (A.lower j)
    omega

theorem HalfOpenLatticeBox.SeparatedBy.extrudedBox
    {A B : HalfOpenLatticeBox 3} {gap : ℤ}
    (h : A.SeparatedBy B gap) (normal : Fin 4) (a b : ℤ) (lengthA lengthB : ℕ) :
    (ContinuousRectangleTilings.extrudedBox normal a lengthA A).SeparatedBy
      (ContinuousRectangleTilings.extrudedBox normal b lengthB B) gap := by
  obtain ⟨j, h⟩ := h
  refine ⟨normal.succAbove j, ?_⟩
  simpa only [extrudedBox_transverse_lower, extrudedBox_transverse_upper] using h

end ContinuousRectangleTilings

end

/-! Select the export windows wholly on one side of each contracted
physical interval. Stretching then preserves the literal outlet widths. -/

set_option autoImplicit false
set_option maxHeartbeats 4100000
noncomputable section

namespace ContinuousRectangleTilings



namespace OrientedFatFaceFrame



end OrientedFatFaceFrame





theorem SingleHoleContraction.stretch_width_eq_of_outside {d M minimum : ℕ}
    {A H : HalfOpenLatticeBox d} (C : SingleHoleContraction M minimum A H)
    (j : Fin d) (lo hi : ℤ) (hOrder : lo ≤ hi)
    (hAway : hi ≤ C.hole.lower j ∨ C.hole.upper j ≤ lo) :
    C.stretch j hi - C.stretch j lo = hi - lo := by
  rcases hAway with h | h
  · rw [C.below j hi h, C.below j lo (hOrder.trans h)]
  · rw [C.above j hi (h.trans hOrder), C.above j lo h]
    ring





end ContinuousRectangleTilings

end

/-! Read an export inside a chosen projected face window after the
single-hole contraction is stretched back to the physical box. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace ContinuousRectangleTilings

theorem DirectedFacePacket.stretch_inside_longRunExit_p2mProof_6c447df55789
    {P : Finset (Box 4)} (i : Fin 4) (M : ℕ+) {minimum a K gap : ℕ} (ha : 0 < a)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {B physical : HalfOpenLatticeBox 3}
    (C : SingleHoleContraction (M : ℕ) minimum B physical)
    {cap : HalfOpenLatticeBox 3}
    {W : OrientedFatFaceFrame (fun b : Bool => if b then cap else C.base) (a * (M : ℕ)) false true}
    {q : RectangleChargeRing (deleteAxisPalette P i)}
    (T : DirectedFacePacket (K := K) (deleteAxisPalette P i) W q gap)
    (hLower : W.frame.lowerCell = false) (exit : Fin 3)
    (hAxis : W.frame.axis = exit) (hLevel : W.frame.level = C.base.upper exit)
    (start : ℤ) (length : ℕ) :
    let inside := C.base.finsetCells ∩ T.region
    let whole := extrudedRegion i start length C.base.finsetCells
    let hole := extrudedRegion i start length C.hole.finsetCells
    let exported := extrudedRegion i start length inside
    Disjoint hole exported → (hole ∪ exported) ⊆ whole →
    FiniteRegionTiling P (whole \ (hole ∪ exported)) →
    ∃ ports : Fin T.count → HalfOpenLatticeBox 4,
      let kept := (Finset.univ : Finset (Fin T.count)).biUnion (fun p => (ports p).finsetCells)
      let physicalCells := extrudedRegion i start length physical.finsetCells
      let boxCells := extrudedRegion i start length B.finsetCells
      (∀ p, (ports p).lower i = start ∧ (ports p).upper i = start + (length : ℤ) ∧
        (ports p).upper (i.succAbove exit) = B.upper exit ∧
        ∀ j ≠ i, (a : ℤ) ≤ (ports p).upper j - (ports p).lower j) ∧
      (∀ p j, (ports p).upper (i.succAbove j) - (ports p).lower (i.succAbove j) ≤
        2 * ((a * (M : ℕ) : ℕ) : ℤ) + (physical.upper j - physical.lower j)) ∧
      (∀ p j, C.stretch j (W.frame.box.lower j) ≤ (ports p).lower (i.succAbove j) ∧
        (ports p).upper (i.succAbove j) ≤ C.stretch j (W.frame.box.upper j)) ∧
      (∀ p j, (W.frame.box.upper j ≤ C.hole.lower j ∨ C.hole.upper j ≤ W.frame.box.lower j) →
        (ports p).upper (i.succAbove j) - (ports p).lower (i.succAbove j) ≤
          2 * ((a * (M : ℕ) : ℕ) : ℤ)) ∧
      (Pairwise fun p q => (ports p).SeparatedBy (ports q) (gap : ℤ)) ∧
      Pairwise (fun p q => Disjoint (ports p).finsetCells (ports q).finsetCells) ∧
      Disjoint physicalCells kept ∧ physicalCells ∪ kept ⊆ boxCells ∧
      FiniteRegionTiling P (boxCells \ (physicalCells ∪ kept)) := by
  classical
  intro inside whole hole exported hDis hSub hFill
  let fragments (j : Fin T.count) := clipBoxAtFace (T.boxes j) W.frame.axis W.frame.level false
  obtain ⟨hFrag, hWidth, hPair, hSep⟩ := T.literalFragments false
  change ((if W.frame.lowerCell then cap else C.base).finsetCells ∩ T.region =
    Finset.univ.biUnion (fun j => (fragments j).finsetCells)) at hFrag
  rw [hLower] at hFrag
  simp only [Bool.false_eq_true, if_false] at hFrag
  let φ := Fin.insertNth (α := fun _ : Fin 4 => ℤ → ℤ) i id C.stretch
  have hMono (j : Fin 4) : StrictMono (φ j) := by
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · subst j
      simpa only [φ, Fin.insertNth_apply_same] using (strictMono_id : StrictMono (id : ℤ → ℤ))
    · simpa only [φ, Fin.insertNth_apply_succAbove] using C.increasing k
  have hPhase (j : Fin 4) : AdmissibleChargeMesh (M : ℕ) (φ j) := by
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · subst j
      simp only [φ, Fin.insertNth_apply_same, AdmissibleChargeMesh, id_eq, add_sub_cancel_left, Int.ModEq.refl, implies_true]
    · simpa only [φ, Fin.insertNth_apply_succAbove] using C.admissible k
  let ports (j : Fin T.count) := extrudedBox i start length (stretchedLatticeBox C.stretch (fragments j))
  have hPorts : stretchFiniteRegion φ (extrudedRegion i start length (C.base.finsetCells ∩ T.region)) =
      Finset.univ.biUnion (fun j => (ports j).finsetCells) := by
    rw [hFrag, extrudedRegion_biUnion, stretchFiniteRegion_biUnion]
    apply Finset.biUnion_congr rfl
    intro j _
    rw [extrudedRegion_box, stretchFiniteRegion_box _ hMono, stretchedLatticeBox_extrudedBox]
  have hWhole : stretchFiniteRegion φ whole = extrudedRegion i start length B.finsetCells := by
    dsimp only [whole]
    rw [extrudedRegion_box, stretchFiniteRegion_box _ hMono, stretchedLatticeBox_extrudedBox,
      C.ambient_exact, extrudedRegion_box]
  have hHole : stretchFiniteRegion φ hole = extrudedRegion i start length physical.finsetCells := by
    dsimp only [hole]
    rw [extrudedRegion_box, stretchFiniteRegion_box _ hMono, stretchedLatticeBox_extrudedBox,
      C.physical_exact, extrudedRegion_box]
  change stretchFiniteRegion φ exported = _ at hPorts
  have hFragmentWithin (p : Fin T.count) (j : Fin 3) :
      W.frame.box.lower j ≤ (fragments p).lower j ∧
      (fragments p).upper j ≤ W.frame.box.upper j := by
    have hPositive (k : Fin 3) : (fragments p).lower k < (fragments p).upper k :=
      sub_pos.mp ((Int.natCast_pos.mpr ha).trans_le (hWidth p k).1)
    have hs : (fragments p).finsetCells ⊆ W.frame.box.finsetCells := by
      intro u hu
      apply T.inside
      change u ∈ T.region
      have h : u ∈ (Finset.univ : Finset (Fin T.count)).biUnion (fun j => (fragments j).finsetCells) :=
        Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hu⟩
      rw [← hFrag] at h
      exact (Finset.mem_inter.mp h).2
    exact HalfOpenLatticeBox.endpoint_bounds_of_finset_subset hPositive hs j
  refine ⟨ports, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    refine ⟨extrudedBox_normal_lower _ _ _ _, extrudedBox_normal_upper _ _ _ _, ?_, ?_⟩
    · have hp : (fragments p).upper exit = C.base.upper exit := by
        simp only [fragments, clipBoxAtFace, Bool.false_eq_true, if_false, hAxis, Function.update_self]
        exact hLevel
      rw [show ports p = extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p)) from rfl,
        extrudedBox_transverse_upper]
      change C.stretch exit ((fragments p).upper exit) = B.upper exit
      rw [hp]
      change (stretchedLatticeBox C.stretch C.base).upper exit = B.upper exit
      rw [C.ambient_exact]
    · intro j hj
      obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
      have hf := (hWidth p k).1
      have hw : (fragments p).lower k ≤ (fragments p).upper k := (Int.natCast_nonneg a).trans hf |> sub_nonneg.mp
      change (a : ℤ) ≤ (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).upper
        (i.succAbove k) - (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).lower (i.succAbove k)
      rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
      exact hf.trans (intervalLength_le_of_strictMono _ (C.increasing k) hw)
  · intro p j
    change (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).upper
        (i.succAbove j) - (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).lower
        (i.succAbove j) ≤ _
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    have hh := C.stretched_width_le_original j ((fragments p).lower j) ((fragments p).upper j)
    have hw : (fragments p).upper j - (fragments p).lower j ≤ 2 * ((a * (M : ℕ) : ℕ) : ℤ) :=
      (hWidth p j).2.1
    change C.stretch j ((fragments p).upper j) - C.stretch j ((fragments p).lower j) ≤ _
    omega
  · intro p j
    obtain ⟨hlo, hhi⟩ := hFragmentWithin p j
    change _ ≤ (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).lower
      (i.succAbove j) ∧ (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).upper
      (i.succAbove j) ≤ _
    rw [extrudedBox_transverse_lower, extrudedBox_transverse_upper]
    exact ⟨(C.increasing j).monotone hlo, (C.increasing j).monotone hhi⟩
  · intro p j hAway
    obtain ⟨hL, hU⟩ := hFragmentWithin p j
    have hOrd : (fragments p).lower j ≤ (fragments p).upper j :=
      sub_nonneg.mp ((Int.natCast_nonneg a).trans (hWidth p j).1)
    have hFixed := C.stretch_width_eq_of_outside j _ _ hOrd
      (hAway.imp (hU.trans) (fun h => h.trans hL))
    change (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).upper
        (i.succAbove j) - (extrudedBox i start length (stretchedLatticeBox C.stretch (fragments p))).lower
        (i.succAbove j) ≤ _
    rw [extrudedBox_transverse_upper, extrudedBox_transverse_lower]
    change C.stretch j ((fragments p).upper j) - C.stretch j ((fragments p).lower j) ≤ _
    rw [hFixed]
    exact (hWidth p j).2.1
  · intro p q hpq
    exact ((hSep hpq).stretchedLatticeBox (Int.natCast_nonneg gap) C.stretch C.increasing).extrudedBox
      i start start length length
  · intro p r hpq
    have h := stretchFiniteRegion_disjoint C.increasing (hPair hpq)
    rw [stretchFiniteRegion_box _ C.increasing, stretchFiniteRegion_box _ C.increasing] at h
    rw [show (ports p).finsetCells = _ from (extrudedRegion_box _ _ _ _).symm,
      show (ports r).finsetCells = _ from (extrudedRegion_box _ _ _ _).symm]
    exact extrudedRegion_disjoint _ _ _ h
  · rw [← hHole, ← hPorts]
    exact stretchFiniteRegion_disjoint hMono hDis
  · rw [← hHole, ← hPorts, ← stretchFiniteRegion_union, ← hWhole]
    exact stretchFiniteRegion_mono φ hSub
  · have h := hFill.stretchFiniteRegion (M : ℕ) hM φ hMono hPhase
    rw [stretchFiniteRegion_sdiff φ hMono, stretchFiniteRegion_union, hWhole, hHole, hPorts] at h
    exact h

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.DirectedFacePacket.stretch_inside_longRunExit_p2mProof_6c447df55789 := @ContinuousRectangleTilings.DirectedFacePacket.stretch_inside_longRunExit_p2mProof_6c447df55789
