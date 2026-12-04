-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.phaseProjectedStationary_domain_readback_four
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T11:46:00.686854+00:00
-- url     : https://prove2.me/submissions/014dde26-810a-4697-88dc-b5883e319f27

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_a2.hex_ee.Def_RectangleTilingsGeometricFactors
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands

/-!
# Exact projected charge at literal slice heights

The normal exponent remains an integer Laurent exponent. Only the
transverse coefficients are reduced modulo the projected tile ideal.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

























section Footprints

variable {ι : Type*}







theorem projectedRegionSlice_extrudedRegion_biUnion (i : Fin 4) (z : ℤ)
    (ports : Finset ι) (start : ι → ℤ) (len : ι → ℕ) (base : ι → Finset (Site 3)) :
    projectedRegionSlice i z (ports.biUnion (fun r => extrudedRegion i (start r) (len r) (base r))) =
      (activeProjectedPorts ports start len z).biUnion base := by
  ext v
  simp only [mem_projectedRegionSlice, Finset.mem_biUnion, activeProjectedPorts, Finset.mem_filter]
  constructor
  · rintro ⟨r, hr, hv⟩
    have h := (mem_projectedRegionSlice_extrudedRegion i (start r) z (len r) (base r) v).mp
      ((mem_projectedRegionSlice i z _ v).mpr hv)
    exact ⟨r, ⟨hr, h.1⟩, h.2⟩
  · rintro ⟨r, ⟨hr, hz⟩, hv⟩
    exact ⟨r, hr, (mem_projectedRegionSlice i z _ v).mp
      ((mem_projectedRegionSlice_extrudedRegion i (start r) z (len r) (base r) v).mpr ⟨hz, hv⟩)⟩





end Footprints

end ContinuousRectangleTilings

end

/-! Positively export a non-transport long hole on its literal support. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem extrudedRegion_sdiff_set (i : Fin 4) (start : ℤ) (length : ℕ) (S T : Finset (Site 3)) :
    extrudedRegion i start length (S \ T) =
      extrudedRegion i start length S \ extrudedRegion i start length T := by
  ext u
  simp only [mem_extrudedRegion, Finset.mem_sdiff]
  tauto



end ContinuousRectangleTilings

end

/-!
# Literal slice balance of distinct orientation streams

The transverse coefficients of each literal slice detect only the streams
normal to that slice. Other orientations vanish by the three-dimensional
single-axis annihilator. Arbitrary finite footprints and signed multiplicities
are permitted; no placement or disjointness assumption is needed for this
algebraic separation.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

theorem projectedSliceChargeHom_transverse_coordinate (P : Finset (Box 4))
    (j : Fin 4) (k : Fin 3) :
    projectedSliceChargeHom P j (chargeCoordinate P (j.succAbove k) : RectangleChargeRing P) =
      AddMonoidAlgebra.singleZeroRingHom
        (chargeCoordinate (ContinuousRectangleTilings.deleteAxisPalette P j) k : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P j)) := by
  change projectedSliceLaurentHom P j (latticeMonomial (Pi.single (j.succAbove k) 1)) = _
  rw [← insertZeroSite_single, projectedSliceLaurentHom_monomial, insertZeroSite_apply_normal]
  have he : Fin.removeNth j (insertZeroSite j (Pi.single k 1)) = Pi.single k 1 := by
    funext l
    exact insertZeroSite_apply_transverse j (Pi.single k 1) l
  rw [he]
  rfl

theorem finiteRegionCharge_extruded_factor (P : Finset (Box 4)) (i : Fin 4)
    (a : ℤ) (L : ℕ) (hL : ∀ R ∈ P, (R i : ℕ) ∣ L) (F : Finset (Site 3)) :
    finiteRegionCharge P (extrudedRegion i a L F) =
      intervalFactorCharge (chargeCoordinate P i) a L *
        insertedLaurentCharge P i (∑ u ∈ F, latticeMonomial u) := by
  rw [← projectedExtrusionChargeMap_finiteRegion P i a L hL F]
  have hf : finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P i) F =
      Ideal.Quotient.mk (rectangleChargeIdeal (ContinuousRectangleTilings.deleteAxisPalette P i))
        (∑ u ∈ F, latticeMonomial u) := by rw [finiteRegionCharge, map_sum]
  rw [hf, projectedExtrusionChargeMap_mk]

/-- A stream in another normal orientation disappears from the complete
Laurent-valued transverse-slice charge, before any height is selected. -/
theorem TwoAxisCondition.projectedSliceChargeHom_extruded_off_normal
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (i j : Fin 4) (hij : i ≠ j) (a : ℤ) (L : ℕ) (hML : M ∣ L)
    (F : Finset (Site 3)) :
    projectedSliceChargeHom P j (finiteRegionCharge P (extrudedRegion i a L F)) = 0 := by
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
  have hproj : ∀ R ∈ ContinuousRectangleTilings.deleteAxisPalette P j, ∀ l : Fin 3, (R l : ℕ) ∣ M := by
    intro R hR l
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    exact hM S hS (j.succAbove l)
  have hMzero := (hP.deleteAxisPalette j).singleAxisCharge_eq_zero k M hproj
  have hLzero : geometricFactor
      (chargeCoordinate (ContinuousRectangleTilings.deleteAxisPalette P j) k : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P j)) L = 0 := by
    obtain ⟨c, hc⟩ := geometricFactor_dvd_of_dvd
      (chargeCoordinate (ContinuousRectangleTilings.deleteAxisPalette P j) k : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P j)) hML
    rw [hc, hMzero, zero_mul]
  have hfactor : projectedSliceChargeHom P j
      (geometricFactor (chargeCoordinate P i : RectangleChargeRing P) L) = 0 := by
    rw [← hk, map_geometricFactor, projectedSliceChargeHom_transverse_coordinate,
      ← map_geometricFactor, hLzero, map_zero]
  rw [finiteRegionCharge_extruded_factor P i a L
    (fun R hR => (hM R hR i).trans hML), map_mul]
  unfold intervalFactorCharge
  rw [map_mul, hfactor, mul_zero, zero_mul]

/-- Every actual off-normal slice has zero projected charge, even when the
finite transverse footprint is arbitrarily clipped. -/
theorem TwoAxisCondition.projectedSlice_extruded_off_normal
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (i j : Fin 4) (hij : i ≠ j) (a z : ℤ) (L : ℕ) (hML : M ∣ L)
    (F : Finset (Site 3)) :
    finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P j)
      (projectedRegionSlice j z (extrudedRegion i a L F)) = 0 := by
  rw [← projectedSliceChargeMap_finiteRegion]
  change projectedSliceChargeHom P j (finiteRegionCharge P (extrudedRegion i a L F)) z = 0
  rw [hP.projectedSliceChargeHom_extruded_off_normal M hM i j hij a L hML F]
  rfl











end ContinuousRectangleTilings

end

/-! Literal phase padding for the normal supports of processor blocks. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



private theorem phase_le_step_of_lt (M : ℕ) (hM : 0 < M) {a b : ℤ}
    (h : a ≡ b [ZMOD (M : ℤ)]) (hlt : a < b) : a + (M : ℤ) ≤ b := by
  have hd : (M : ℤ) ∣ b - a := Int.modEq_iff_dvd.mp h
  have hx : 0 < b - a := sub_pos.mpr hlt
  have hh := Int.le_of_dvd hx hd
  have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  omega

/-- A one-period block either avoids a same-phase obstacle support,
or its whole normal interval lies in that literal support. -/
theorem phaseBlock_inside_or_disjoint (M : ℕ) (hM : 0 < M) (phase a b z : ℤ)
    (ha : a ≡ phase [ZMOD (M : ℤ)]) (hb : b ≡ phase [ZMOD (M : ℤ)])
    (hz : z ≡ phase [ZMOD (M : ℤ)]) :
    z + (M : ℤ) ≤ a ∨ b ≤ z ∨ (a ≤ z ∧ z + (M : ℤ) ≤ b) := by
  rcases le_or_gt b z with h | h
  · exact Or.inr (Or.inl h)
  rcases le_or_gt a z with hl | hl
  · exact Or.inr (Or.inr ⟨hl, phase_le_step_of_lt M hM (hz.trans hb.symm) h⟩)
  · exact Or.inl (phase_le_step_of_lt M hM (hz.trans ha.symm) hl)







end ContinuousRectangleTilings

end

/-! Read physical movie columns along the normal of a central phase strip. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



theorem mem_phaseNormalClip {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (a b : ℤ) (u : Site d) :
    u ∈ (phaseNormalClip B i a b).finsetCells ↔
      u ∈ B.finsetCells ∧ a ≤ u i ∧ u i < b := by
  have hB : u ∈ B.finsetCells ↔ B.lower i ≤ u i ∧ u i < B.upper i ∧
      ∀ j ≠ i, B.lower j ≤ u j ∧ u j < B.upper j := by
    simpa only [HalfOpenLatticeBox.axisSlab_eq_self] using B.mem_axisSlab_finsetCells i (B.lower i) (B.upper i) u
  rw [phaseNormalClip, B.mem_axisSlab_finsetCells, hB]
  constructor
  · rintro ⟨hl, hr, hBase⟩
    exact ⟨⟨(le_max_right _ _).trans hl, hr.trans_le (min_le_right _ _), hBase⟩,
      (le_max_left _ _).trans hl, hr.trans_le (min_le_left _ _)⟩
  · rintro ⟨⟨hl, hr, hBase⟩, ha, hb⟩
    exact ⟨max_le ha hl, lt_min hb hr, hBase⟩

/-- The original stationary boxes may touch at entire faces. Cutting out
the central interval keeps exactly all portions in that interval. -/
theorem phaseNormalClip_biUnion {d : ℕ} {ι : Type*} (I : Finset ι) (B : ι → HalfOpenLatticeBox d)
    (i : Fin d) (a b : ℤ) :
    (I.biUnion fun p => (phaseNormalClip (B p) i a b).finsetCells) =
      (I.biUnion fun p => (B p).finsetCells).filter (fun u => a ≤ u i ∧ u i < b) := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_filter, mem_phaseNormalClip]
  constructor
  · rintro ⟨p, hp, hu, hA, hB⟩
    exact ⟨⟨p, hp, hu⟩, hA, hB⟩
  · rintro ⟨⟨p, hp, hu⟩, hA, hB⟩
    exact ⟨p, hp, hu, hA, hB⟩

/-- A full movie-period prism, read in a different normal direction,
is a literal stationary carrier with a projected periodic side. -/
theorem phaseNormalClip_movieCell_readback (movie i : Fin 4) (hne : i ≠ movie)
    (time : ℤ) (height M : ℕ) (hM : M ∣ height) (C : HalfOpenLatticeBox 3) (a b : ℤ) :
    let B := extrudedBox movie time height C
    let E := phaseNormalClip B i a b
    let lo := max a (B.lower i)
    let hi := min b (B.upper i)
    let width := (hi - lo).toNat
    let base := projectedLatticeBox E i
    lo ≤ hi →
    E.finsetCells = extrudedRegion i lo width base.finsetCells ∧
    lo + (width : ℤ) = hi ∧
    ∃ j, (M : ℤ) ∣ base.upper j - base.lower j := by
  intro B E lo hi width base hOrder
  have hCast : (width : ℤ) = hi - lo := Int.toNat_of_nonneg (sub_nonneg.mpr hOrder)
  have hLength : lo + (width : ℤ) = hi := by omega
  have hLow : E.lower i = lo := Function.update_self _ _ _
  have hHigh : E.upper i = lo + (width : ℤ) := by
    rw [hLength]
    exact Function.update_self _ _ _
  have hE := extrudedBox_projected_eq_of_normal_endpoints E i lo width hLow hHigh
  refine ⟨?_, hLength, ?_⟩
  · rw [extrudedRegion_box, hE]
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne.symm
    refine ⟨j, ?_⟩
    change (M : ℤ) ∣ E.upper (i.succAbove j) - E.lower (i.succAbove j)
    rw [hj]
    change (M : ℤ) ∣ Function.update B.upper i hi movie - Function.update B.lower i lo movie
    rw [Function.update_of_ne hne.symm, Function.update_of_ne hne.symm]
    simp only [B, extrudedBox_normal_upper, extrudedBox_normal_lower, add_sub_cancel_left]
    exact Int.natCast_dvd_natCast.mpr hM

end ContinuousRectangleTilings

end

/-! Literal carrier readback for an assembled phase collector. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

/-- All phase-aligned old cells are read on their exact clipped
supports. This includes whole physical rooms crossing a cap cut. -/
theorem phaseNormalClip_stationaryFamily {ι : Type*} (I : Finset ι)
    (B : ι → HalfOpenLatticeBox 3) (movie i : Fin 4) (hne : i ≠ movie)
    (time : ℤ) (height M : ℕ) (hM : M ∣ height) (start finish : ℤ) :
    let C (p : ι) := extrudedBox movie time height (B p)
    let lo (p : ι) := max start ((C p).lower i)
    let hi (p : ι) := min finish ((C p).upper i)
    let active := I.filter (fun p => lo p ≤ hi p)
    let width (p : ι) := (hi p - lo p).toNat
    let base (p : ι) := projectedLatticeBox (phaseNormalClip (C p) i start finish) i
    (∀ p ∈ active, lo p + (width p : ℤ) = hi p ∧
      ∃ j, (M : ℤ) ∣ (base p).upper j - (base p).lower j) ∧
    (∀ p ∈ active, extrudedRegion i (lo p) (width p) (base p).finsetCells =
      (phaseNormalClip (C p) i start finish).finsetCells) ∧
    (active.biUnion fun p => extrudedRegion i (lo p) (width p) (base p).finsetCells) =
      (I.biUnion fun p => (C p).finsetCells).filter (fun u => start ≤ u i ∧ u i < finish) := by
  classical
  intro C lo hi active width base
  have h (p : ι) (hp : p ∈ active) :=
    phaseNormalClip_movieCell_readback movie i hne time height M hM (B p) start finish (Finset.mem_filter.mp hp).2
  have hCells (p : ι) (hp : p ∈ active) : extrudedRegion i (lo p) (width p) (base p).finsetCells =
      (phaseNormalClip (C p) i start finish).finsetCells := (h p hp).1.symm
  refine ⟨fun p hp => (h p hp).2, hCells, ?_⟩
  rw [Finset.biUnion_congr rfl hCells, ← phaseNormalClip_biUnion I C i start finish]
  ext u
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hu⟩
    exact ⟨p, (Finset.mem_filter.mp hp).1, hu⟩
  · rintro ⟨p, hp, hu⟩
    have hNorm := (mem_phaseNormalClip (C p) i start finish u).mp hu
    have hC := ((C p).mem_finsetCells_iff u).mp hNorm.1 i
    have hlo : lo p ≤ u i := max_le hNorm.2.1 hC.1
    have hhi : u i < hi p := lt_min hNorm.2.2 hC.2
    exact ⟨p, Finset.mem_filter.mpr ⟨hp, hlo.trans hhi.le⟩, hu⟩



end ContinuousRectangleTilings

end

/-! Recover the exact projected domain at each phase block, even when
the stationary cells were chosen with shared internal faces. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

namespace ContinuousRectangleTilings

theorem projectedRegionSlice_box_of_inside (B : HalfOpenLatticeBox 4)
    (i : Fin 4) (z : ℤ) (hLo : B.lower i ≤ z) (hHi : z < B.upper i) :
    projectedRegionSlice i z B.finsetCells = (projectedLatticeBox B i).finsetCells := by
  ext v
  rw [mem_projectedRegionSlice, HalfOpenLatticeBox.mem_finsetCells_iff,
    HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro h j
    simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using h (i.succAbove j)
  · intro h j
    obtain he | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j
    · subst j
      simpa only [Fin.insertNth_apply_same] using And.intro hLo hHi
    · simpa only [projectedLatticeBox, Fin.removeNth, Fin.insertNth_apply_succAbove] using h k

theorem TwoAxisCondition.phaseProjectedStationary_domain_readback_four_p2mProof_dcdf48ea8b8e
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι : Type} (I : Finset ι) (C : ι → HalfOpenLatticeBox 3)
    (A : HalfOpenLatticeBox 3) (movie : Fin 4) (axis : Fin 3)
    (time : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height)
    (start finish anchor z : ℤ)
    (hStart : A.lower axis ≤ start) (hFinish : finish ≤ A.upper axis)
    (hAt : start ≤ z ∧ z < finish) (hPhase : z ≡ anchor [ZMOD (M : ℤ)])
    (hAligned : ∀ p ∈ I, max start ((C p).lower axis) ≡ anchor [ZMOD (M : ℤ)] ∧
      min finish ((C p).upper axis) ≡ anchor [ZMOD (M : ℤ)]) :
    let target := movie.succAbove axis
    let ambient := extrudedBox movie time height A
    let lifted (p : ι) := extrudedBox movie time height (C p)
    let lower (p : ι) := max start ((lifted p).lower target)
    let upper (p : ι) := min finish ((lifted p).upper target)
    let projected (p : ι) := projectedLatticeBox (phaseNormalClip (lifted p) target start finish) target
    let active := I.filter fun p => lower p ≤ z ∧ z + (M : ℤ) ≤ upper p
    let removed := I.biUnion fun p => (C p).finsetCells
    let domain := (projectedLatticeBox ambient target).finsetCells \ active.biUnion (fun p => (projected p).finsetCells)
    projectedRegionSlice target z (extrudedRegion movie time height (A.finsetCells \ removed)) = domain ∧
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target) domain = 0 := by
  classical
  intro target ambient lifted lower upper projected active removed domain
  have hNe : target ≠ movie := Fin.succAbove_ne movie axis
  have hAmbientLo : ambient.lower target ≤ z := by
    simpa only [ambient, target, extrudedBox_transverse_lower] using hStart.trans hAt.1
  have hAmbientHi : z < ambient.upper target := by
    simpa only [ambient, target, extrudedBox_transverse_upper] using hAt.2.trans_le hFinish
  let aligned := I.filter fun p => lower p ≤ upper p
  let width (p : ι) := (upper p - lower p).toNat
  obtain ⟨hWidth, _, hRead⟩ := phaseNormalClip_stationaryFamily I C movie target hNe time height M hHeight start finish
  change
    (∀ p ∈ aligned, lower p + (width p : ℤ) = upper p ∧
      ∃ j, (M : ℤ) ∣ (projected p).upper j - (projected p).lower j) at hWidth
  change
    (aligned.biUnion fun p => extrudedRegion target (lower p) (width p) (projected p).finsetCells) =
    (I.biUnion fun p => (lifted p).finsetCells).filter (fun u => start ≤ u target ∧ u target < finish) at hRead
  have hLifted : I.biUnion (fun p => (lifted p).finsetCells) = extrudedRegion movie time height removed := by
    simp only [lifted, ← extrudedRegion_box, removed, extrudedRegion_biUnion]
  rw [hLifted] at hRead
  have hNoClip (U : Finset (Site 4)) :
      projectedRegionSlice target z (U.filter (fun u => start ≤ u target ∧ u target < finish)) =
        projectedRegionSlice target z U := by
    ext v
    simp only [mem_projectedRegionSlice, Finset.mem_filter, Fin.insertNth_apply_same, hAt.1, hAt.2, and_true]
  have hActive : activeProjectedPorts aligned lower width z = active := by
    ext p
    simp only [activeProjectedPorts, active, aligned, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp, hOrder⟩, hL, hU⟩
      have ha : p ∈ aligned := Finset.mem_filter.mpr ⟨hp, hOrder⟩
      have hEnd : lower p + (width p : ℤ) = upper p := (hWidth p ha).1
      have hUpper : z < upper p := hEnd ▸ hU
      have hEnds : lower p ≡ anchor [ZMOD (M : ℤ)] ∧ upper p ≡ anchor [ZMOD (M : ℤ)] := by
        simpa only [lower, upper, target, lifted, extrudedBox_transverse_lower,
          extrudedBox_transverse_upper] using hAligned p hp
      have hinside := phaseBlock_inside_or_disjoint (M : ℕ) M.pos anchor (lower p) (upper p) z
        hEnds.1 hEnds.2 hPhase
      rcases hinside with h | h | h
      · have qm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
        omega
      · omega
      · exact ⟨hp, hL, h.2⟩
    · rintro ⟨hp, hl, hh⟩
      have hm : (0 : ℤ) < (M : ℤ) := by exact_mod_cast M.pos
      have hBounds : lower p ≤ upper p := by omega
      have ha : p ∈ aligned := Finset.mem_filter.mpr ⟨hp, hBounds⟩
      have hEnd : lower p + (width p : ℤ) = upper p := (hWidth p ha).1
      exact ⟨⟨hp, hBounds⟩, hl, by rw [hEnd]; omega⟩
  have hRemoved : projectedRegionSlice target z (extrudedRegion movie time height removed) =
      active.biUnion (fun p => (projected p).finsetCells) := by
    rw [← hNoClip, ← hRead, projectedRegionSlice_extrudedRegion_biUnion, hActive]
  have hDomain : projectedRegionSlice target z (extrudedRegion movie time height (A.finsetCells \ removed)) = domain := by
    rw [extrudedRegion_sdiff_set, projectedRegionSlice_sdiff, extrudedRegion_box,
      projectedRegionSlice_box_of_inside ambient target z hAmbientLo hAmbientHi, hRemoved]
  refine ⟨hDomain, ?_⟩
  rw [← hDomain]
  exact hP.projectedSlice_extruded_off_normal M hM movie target hNe.symm time z height hHeight _

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.phaseProjectedStationary_domain_readback_four_p2mProof_dcdf48ea8b8e := @ContinuousRectangleTilings.TwoAxisCondition.phaseProjectedStationary_domain_readback_four_p2mProof_dcdf48ea8b8e
