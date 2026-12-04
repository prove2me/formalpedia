-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_normalized_compact_array_family
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:23:23.721434+00:00
-- url     : https://prove2.me/submissions/c1ac4f8a-5083-495a-aff8-bcaf4fea37b8

import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_3f.hex_f5.Def_RectangleTilingsRelocation
import Definitions.hex_6a.hex_3c.Def_RectangleTilingsActualPaletteCapacity
import Definitions.hex_ee.hex_c1.Def_RectangleTilingsSignedPalettes
import Definitions.hex_c0.hex_c7.Def_RectangleTilingsActualOrthantAggregation
import Definitions.hex_3a.hex_1b.Def_RectangleTilingsActualCompactRequests
import Definitions.hex_9e.hex_f3.Def_RectangleTilingsActualCompactFamilyPlacement
import Definitions.hex_9a.hex_c2.Def_RectangleTilingsCompactFamilyRequestLabels
import Definitions.hex_2c.hex_d8.Def_RectangleTilingsActualJointPrivateSlots
import Definitions.hex_e5.hex_77.Def_RectangleTilingsCompactRelocation
import Definitions.hex_8f.hex_e6.Def_RectangleTilingsActualCompactPositiveFamilies
import Definitions.hex_3e.hex_9a.Def_RectangleTilingsActualCompactCorrectionRequests
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_1a.hex_4b.Def_RectangleTilingsActualRunPaletteCapacity
import Definitions.hex_65.hex_f2.Def_RectangleTilingsDirectionalModuli
import Definitions.hex_17.hex_59.Def_RectangleTilingsProtectedCorePlacement
import Definitions.hex_2d.hex_8d.Def_RectangleTilingsActualProtectedFamilyNormalization
import Definitions.hex_16.hex_99.Def_RectangleTilingsPaletteBoundaryGaps
import Definitions.hex_8f.hex_2f.Def_RectangleTilingsActualCompactCorrectionGeometry
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_d6.hex_d8.Def_RectangleTilingsActualSelectedClassCatalogue
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_52.hex_cd.Def_RectangleTilingsActualGlobalPaletteSeparation
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_b1.hex_79.Def_RectangleTilingsProtectedFamilySelection
import Definitions.hex_2c.hex_63.Def_RectangleTilingsProtectedFamilyMerging
import Definitions.hex_9d.hex_fe.Def_RectangleTilingsActualRequestWindows
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_81.hex_89.Def_RectangleTilingsProtectedFamilyDirectionalSelection
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_b1.hex_30.Def_RectangleTilingsTerminalRunFragments
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_8e.hex_5b.Def_RectangleTilingsActualCompactSourceBounds
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_df.hex_ad.Def_RectangleTilingsRelativeRunPackets
import Definitions.hex_48.hex_3d.Def_RectangleTilingsSignedPositiveCorrections
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_d3.hex_fd.Def_RectangleTilingsActualSelectedCorePadding
import Theorems.hex_a1.hex_27.Thm_ContinuousRectangleTilings_ActualCompactCorrectionChoice_terminal_fragment_widths
import Theorems.hex_e0.hex_c6.Thm_ContinuousRectangleTilings_ActualPrivateCompactComponent_positive_corrections_exact_owner_vector
import Theorems.hex_6b.hex_d3.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_privateRoutedEdgePalette_bound

/-!
# Coherent incidence vectors of actual complete carriers

The vector is obtained by partitioning one physical region by the actual
coarse-owner map. Grouping an aligned family preserves this entire vector
at once. When the original tile sides divide the macro mesh, every complete
family has an explicit original-grid tiling, and its incidence vector is
balanced. This concerns full carriers, before any independent slot choices.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators











theorem actualCarrierVector_eq_zero_outside {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (P : Finset (Box d)) (U : Finset (Site d)) {D : HalfOpenLatticeBox d}
    (hD : D ∉ actualCarrierSlots F x U) : actualCarrierVector F x P U D = 0 := by
  classical
  have he : actualCarrierFragment F x U D = ∅ := by
    ext z
    simp only [actualCarrierFragment, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hz he
    exact hD (Finset.mem_image.mpr ⟨z, hz, he⟩)
  simp only [actualCarrierVector, he, finiteRegionCharge, Finset.sum_empty]























































end ContinuousRectangleTilings

end

/-!
# Separating compact carriers and long face rods

A core uses at most three cut coordinates. A face rod has one cut
coordinate, one long direction, and two private lane coordinates.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

namespace HalfOpenLatticeBox







end HalfOpenLatticeBox

private theorem exists_axis_outside_small_set {s : Finset (Fin 4)} (hs : s.card ≤ 3) :
    ∃ i, i ∉ s := by
  classical
  by_contra! h
  have he : s = Finset.univ := Finset.eq_univ_of_forall h
  rw [he] at hs
  norm_num at hs

private theorem faceRods_have_separating_axis
    (face₁ run₁ face₂ run₂ : Fin 4) :
    (face₁ ≠ face₂ ∧ face₁ ≠ run₂) ∨
    ∃ i, (i ≠ face₁ ∧ i ≠ run₁) ∧ i ≠ face₂ ∧ i ≠ run₂ := by
  classical
  by_cases hface : face₁ = face₂
  · obtain ⟨i, hi⟩ := exists_axis_outside_small_set (s := {face₂, run₁, run₂})
      Finset.card_le_three
    exact Or.inr ⟨i, by simpa [hface, and_assoc, and_left_comm, and_comm] using hi⟩
  · by_cases hrun : face₁ = run₂
    · obtain ⟨i, hi⟩ := exists_axis_outside_small_set (s := {face₂, run₁, run₂})
        Finset.card_le_three
      exact Or.inr ⟨i, by simpa [hrun, and_assoc, and_left_comm, and_comm] using hi⟩
    · exact Or.inl ⟨hface, hrun⟩

/-- Any lane coordinate of the second carrier separates it from a core.
A cut coordinate of the core uses clearance; a free coordinate uses the
two distinct lane assignments. -/
theorem core_disjoint_of_lane {B C : HalfOpenLatticeBox 4}
    (cuts : Finset (Fin 4)) (lane : Fin 4)
    (hcut : lane ∈ cuts → B.SeparatedOnAxis C lane)
    (hfree : lane ∉ cuts → B.SeparatedOnAxis C lane) :
    Disjoint B.cells C.cells := by
  by_cases h : lane ∈ cuts
  · exact (hcut h).disjoint
  · exact (hfree h).disjoint

/-- Compact carriers with at most three cuts separate using the lane of
the second carrier. -/
theorem core_core_disjoint {B C : HalfOpenLatticeBox 4}
    (cuts₁ cuts₂ : Finset (Fin 4)) (hcount : cuts₂.card ≤ 3)
    (hcut : ∀ i ∈ cuts₁, i ∉ cuts₂ → B.SeparatedOnAxis C i)
    (hlane : ∀ i ∉ cuts₁, i ∉ cuts₂ → B.SeparatedOnAxis C i) :
    Disjoint B.cells C.cells := by
  obtain ⟨i, hi⟩ := exists_axis_outside_small_set hcount
  exact core_disjoint_of_lane cuts₁ i (fun h => hcut i h hi) (fun h => hlane i h hi)

/-- A core and a face rod have the same separation argument even when the
rod's literal run approaches another cut plane. -/
theorem core_rod_disjoint {B C : HalfOpenLatticeBox 4}
    (cuts : Finset (Fin 4)) (face run : Fin 4)
    (hcut : ∀ i ∈ cuts, i ≠ face → i ≠ run → B.SeparatedOnAxis C i)
    (hlane : ∀ i ∉ cuts, i ≠ face → i ≠ run → B.SeparatedOnAxis C i) :
    Disjoint B.cells C.cells := by
  classical
  obtain ⟨i, hi⟩ := exists_axis_outside_small_set (s := {face, run})
    (Finset.card_le_two.trans (by decide))
  have h : i ≠ face ∧ i ≠ run := by simpa using hi
  exact core_disjoint_of_lane cuts i (fun hi => hcut i hi h.1 h.2)
    (fun hi => hlane i hi h.1 h.2)

/-- Face rods separate either by normal clearance or by a common private
lane. In the exchanged normal/run case the common lane is still available. -/
theorem rod_rod_disjoint {B C : HalfOpenLatticeBox 4}
    (face₁ run₁ face₂ run₂ : Fin 4)
    (hface : face₁ ≠ face₂ → face₁ ≠ run₂ → B.SeparatedOnAxis C face₁)
    (hlane : ∀ i, i ≠ face₁ → i ≠ run₁ → i ≠ face₂ → i ≠ run₂ → B.SeparatedOnAxis C i) :
    Disjoint B.cells C.cells := by
  obtain ⟨hf, hr⟩ | ⟨i, ⟨hf₁, hr₁⟩, hf₂, hr₂⟩ :=
    faceRods_have_separating_axis face₁ run₁ face₂ run₂
  · exact (hface hf hr).disjoint
  · exact (hlane i hf₁ hr₁ hf₂ hr₂).disjoint









end ContinuousRectangleTilings

/-!
# Positive packet requests for actual run routing

Packet counts are fixed for a finite projected charge alphabet before lane
origins, lane gaps or literal normal lengths are selected. Physical owner
identification is certified by explicit coordinate window containment.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

























namespace CenteredPositiveRunPacket

variable {P : Finset (Box 4)} {i : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
  {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
  {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {gap : ℕ}
  {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ}









end CenteredPositiveRunPacket























theorem actualCarrierVector_biUnion {d nearFactor gap : ℕ} {ι : Type*} [DecidableEq ι]
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d))
    (requests : Finset ι) (region : ι → Finset (Site d))
    (hdisjoint : (requests : Set ι).PairwiseDisjoint region) (D : HalfOpenLatticeBox d) :
    actualCarrierVector F x P (requests.biUnion region) D =
      ∑ e ∈ requests, actualCarrierVector F x P (region e) D := by
  classical
  have he : actualCarrierFragment F x (requests.biUnion region) D =
      requests.biUnion (fun e => actualCarrierFragment F x (region e) D) := by
    ext u
    simp only [actualCarrierFragment, Finset.mem_filter, Finset.mem_biUnion]
    aesop
  have hd : (requests : Set ι).PairwiseDisjoint (fun e => actualCarrierFragment F x (region e) D) := by
    intro e he f hf hne
    exact (hdisjoint he hf hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold actualCarrierVector
  rw [he]
  unfold finiteRegionCharge
  exact Finset.sum_biUnion hd























end ContinuousRectangleTilings

end

/-!
# Literal intervals for relocation corrections

A normal displacement of a box transfers two literal intervals at its
ends. The identity remains exact after intersection with each coarse region.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem sum_axisSlab_inter_split {d : ℕ} {A : Type*} [AddCommMonoid A]
    (B : HalfOpenLatticeBox d) (i : Fin d) (region : Finset (Site d)) (charge : Site d → A)
    (a b c : ℤ) (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ u ∈ (B.axisSlab i a b).finsetCells ∩ region, charge u) +
      (∑ u ∈ (B.axisSlab i b c).finsetCells ∩ region, charge u) =
      ∑ u ∈ (B.axisSlab i a c).finsetCells ∩ region, charge u := by
  classical
  have hd : Disjoint ((B.axisSlab i a b).finsetCells ∩ region)
      ((B.axisSlab i b c).finsetCells ∩ region) :=
    (B.axisSlab_finsetCells_disjoint i a b c).mono Finset.inter_subset_left Finset.inter_subset_left
  have he : ((B.axisSlab i a b).finsetCells ∩ region) ∪
      ((B.axisSlab i b c).finsetCells ∩ region) =
      ((B.axisSlab i a b).finsetCells ∪ (B.axisSlab i b c).finsetCells) ∩ region := by
    ext u
    simp only [Finset.mem_union, Finset.mem_inter]
    tauto
  rw [← Finset.sum_union hd, he, B.axisSlab_finsetCells_split i a b c hab hbc]

/-- Difference of the displaced and original incidence charges. The formula
is exact for every fragment region and keeps the two end intervals literal. -/
theorem axisSlab_fragment_relocation {d : ℕ} {A : Type*} [AddCommGroup A]
    (B : HalfOpenLatticeBox d) (i : Fin d) (region : Finset (Site d)) (charge : Site d → A)
    (a : ℤ) (length displacement : ℕ) :
    (∑ u ∈ (B.axisSlab i (a + (displacement : ℤ))
        (a + (length : ℤ) + (displacement : ℤ))).finsetCells ∩ region, charge u) -
      (∑ u ∈ (B.axisSlab i a (a + (length : ℤ))).finsetCells ∩ region, charge u) =
    (∑ u ∈ (B.axisSlab i (a + (length : ℤ))
        (a + (length : ℤ) + (displacement : ℤ))).finsetCells ∩ region, charge u) -
      (∑ u ∈ (B.axisSlab i a (a + (displacement : ℤ))).finsetCells ∩ region, charge u) := by
  let b := a + (length : ℤ)
  let c := a + (displacement : ℤ)
  let e := a + (length : ℤ) + (displacement : ℤ)
  let F (lo hi : ℤ) := ∑ u ∈ (B.axisSlab i lo hi).finsetCells ∩ region, charge u
  have hbase : F a b + F b e = F a e :=
    sum_axisSlab_inter_split B i region charge a b e (by dsimp [b]; omega)
      (by dsimp [b, e]; omega)
  have hmove : F a c + F c e = F a e :=
    sum_axisSlab_inter_split B i region charge a c e (by dsimp [c]; omega)
      (by dsimp [c, e]; omega)
  change F c e - F a b = F b e - F a c
  calc
    _ = (F a c + F c e) - (F a b + F a c) := by abel
    _ = (F a b + F b e) - (F a b + F a c) := by rw [hmove, hbase]
    _ = _ := by abel



/-- Relocation in one coordinate has a signed correction supported on two
boxes of width equal to the displacement, in each individual incidence slot. -/
theorem axisSlab_charge_relocation {d : ℕ} (P : Finset (Box d))
    (B : HalfOpenLatticeBox d) (i : Fin d) (region : Finset (Site d))
    (a : ℤ) (length displacement : ℕ) :
    finiteRegionCharge P (((B.axisSlab i a (a + (length : ℤ))).translate
      (Pi.single i (displacement : ℤ))).finsetCells ∩ region) -
      finiteRegionCharge P ((B.axisSlab i a (a + (length : ℤ))).finsetCells ∩ region) =
    finiteRegionCharge P ((B.axisSlab i (a + (length : ℤ))
      (a + (length : ℤ) + (displacement : ℤ))).finsetCells ∩ region) -
      finiteRegionCharge P ((B.axisSlab i a (a + (displacement : ℤ))).finsetCells ∩ region) := by
  rw [B.translate_axisSlab_single]
  exact axisSlab_fragment_relocation B i region
    (fun u => Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial u))
    a length displacement

end ContinuousRectangleTilings

/-!
# Literal endpoint corrections for compact relocation

The hull stays in one actual owner stratum in the moving coordinate.
A common projected routing on this hull restricts to both end corrections.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators





theorem compactRelocationRun_endpoints {d : ℕ} (B : HalfOpenLatticeBox d)
    (i : Fin d) (D : ℕ) (upper : Bool) :
    let start := if upper then B.upper i else B.lower i
    (compactRelocationRun B i D upper).lower i = start ∧
      (compactRelocationRun B i D upper).upper i = start + (D : ℤ) := by
  simp [compactRelocationRun, HalfOpenLatticeBox.axisSlab]

private theorem runGeometryCells_eq_finsetCells {d : ℕ} (B : HalfOpenLatticeBox d) :
    runGeometryCells B = B.finsetCells := by
  ext u
  rw [mem_runGeometryCells, B.mem_finsetCells_iff]

private theorem axisSlab_of_own_bounds {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) :
    B.axisSlab i (B.lower i) (B.upper i) = B := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases hj : j = i
  all_goals first
    | subst j; simp [HalfOpenLatticeBox.axisSlab]
    | simp [HalfOpenLatticeBox.axisSlab]

theorem compactRelocation_exact_owner_vector {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d))
    (B : HalfOpenLatticeBox d) (i : Fin d) (D : ℕ) (hB : B.lower i ≤ B.upper i)
    (owner : HalfOpenLatticeBox d) :
    actualCarrierVector F x P (runGeometryCells (B.translate (Pi.single i (D : ℤ)))) owner +
      actualCarrierVector F x P (runGeometryCells (compactRelocationRun B i D false)) owner -
      actualCarrierVector F x P (runGeometryCells (compactRelocationRun B i D true)) owner =
      actualCarrierVector F x P (runGeometryCells B) owner := by
  classical
  by_cases he : ∃ u, F.boxAt x u = owner
  · let length := (B.upper i - B.lower i).toNat
    have hlength : B.lower i + (length : ℤ) = B.upper i := by
      rw [Int.toNat_of_nonneg (sub_nonneg.mpr hB)]
      omega
    have h := axisSlab_charge_relocation P B i (runGeometryCells owner) (B.lower i) length D
    rw [hlength, axisSlab_of_own_bounds] at h
    unfold actualCarrierVector
    rw [actualCarrierFragment_eq_inter F x _ he, actualCarrierFragment_eq_inter F x _ he,
      actualCarrierFragment_eq_inter F x _ he, actualCarrierFragment_eq_inter F x _ he]
    simp only [runGeometryCells_eq_finsetCells] at h ⊢
    simp only [compactRelocationRun, Bool.false_eq_true, if_false, if_true]
    abel_nf at h ⊢
    exact sub_eq_zero.mp (by
      linear_combination h)
  · have hzero (U : Finset (Site d)) : actualCarrierVector F x P U owner = 0 := by
      apply actualCarrierVector_eq_zero_outside
      intro hh
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hh
      exact he ⟨u, hu⟩
    simp only [hzero, add_zero, sub_zero]



theorem compactRelocationRun_nested_hull {d : ℕ} (B : HalfOpenLatticeBox d)
    (i : Fin d) (D : ℕ) (upper : Bool) (hB : ∀ j, B.lower j ≤ B.upper j) :
    (compactRelocationRun B i D upper).IsNestedIn (compactRelocationHull B i D) := by
  intro j
  by_cases hj : j = i
  · subst j
    have hh := hB i
    cases upper <;>
      simp only [compactRelocationRun, compactRelocationHull, HalfOpenLatticeBox.axisSlab,
        Function.update_self, Bool.false_eq_true, if_false, if_true] <;>
      omega
  · simp only [compactRelocationRun, compactRelocationHull, HalfOpenLatticeBox.axisSlab,
      Function.update_of_ne hj, le_refl, true_and, and_true]
    exact hB j

/-- In a common coarse stratum every owner meeting the sweep contains
its full normal interval. This implies that all horizontal slices use
exactly the same owner map. -/
theorem normalOwnerInvariant_of_full_interval {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (B : HalfOpenLatticeBox d) (i : Fin d)
    (h : ∀ E ∈ actualCarrierSlots F x (runGeometryCells B),
      E.lower i ≤ B.lower i ∧ B.upper i ≤ E.upper i) :
    NormalOwnerInvariant F x B i := by
  classical
  intro u hu v hv hrest
  have hU := h (F.boxAt x u)
    (Finset.mem_image.mpr ⟨u, (mem_runGeometryCells _ _).mpr hu, rfl⟩)
  have hV : v ∈ (F.boxAt x u).cells := by
    intro j
    by_cases hj : j = i
    · subst j
      exact ⟨hU.1.trans (hv i).1, (hv i).2.trans_le hU.2⟩
    · simpa only [hrest j hj] using (F.boxAt_contains x u j)
  exact (F.boxAt_agrees_on_box x hV).symm















private theorem projectedLatticeBox_axisSlab (B : HalfOpenLatticeBox 4) (i : Fin 4) (l u : ℤ) :
    projectedLatticeBox (B.axisSlab i l u) i = projectedLatticeBox B i := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [projectedLatticeBox, Fin.removeNth, HalfOpenLatticeBox.axisSlab]

/-- The zero projected charge comes from the source carrier's actual
original-grid tiling. The hull itself is not used as a signed assumption. -/
theorem exists_compactRelocation_commonRouting {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 4) (i : Fin 4) (D : ℕ) (R : ↥P)
    (hB : ∀ j, B.lower j < B.upper j)
    (hGrid : ∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j)
    (hstable : NormalOwnerInvariant F x (compactRelocationHull B i D) i)
    (N : ℕ) (hN : Fintype.card (CommonIntervalSlot F x (compactRelocationHull B i D) i) ≤ N) :
    ∃ T : CommonIntervalOwnerRouting F x P (compactRelocationHull B i D) i
        (fun E : CommonIntervalSlot F x (compactRelocationHull B i D) i => E.val),
      ∀ E H, T.weight E H ∈ actualRunWeightCatalogue P i M N := by
  have hBzero : finiteRegionCharge P (runGeometryCells B) = 0 := by
    obtain ⟨T, _, hDisj, hCover⟩ := exists_multipleGridTiling B R (fun j => (hB j).le) hGrid
    rw [runGeometryCells_eq_finsetCells]
    exact (show FiniteRegionTiling P B.finsetCells from ⟨T, hDisj, hCover⟩).charge_eq_zero
  let W := compactRelocationHull B i D
  have hW (j : Fin 4) : W.lower j < W.upper j := by
    have h := hB j
    by_cases hj : j = i
    · subst j
      simp only [W, compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_self]
      omega
    · simpa only [W, compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj] using h
  have hzero := finiteRegionCharge_projectedSlice_eq_zero P i (B.lower i) _ hBzero
  have hp : projectedRegionSlice i (W.lower i) (runGeometryCells W) =
      projectedRegionSlice i (B.lower i) (runGeometryCells B) := by
    rw [projectedRegionSlice_box W i _ ⟨le_rfl, hW i⟩,
      projectedRegionSlice_box B i _ ⟨le_rfl, hB i⟩]
    exact congrArg HalfOpenLatticeBox.finsetCells (projectedLatticeBox_axisSlab B i _ _)
  exact exists_common_interval_routing_in_catalogue F x hP M hMpos hM W
    ⟨W.lower, fun j => ⟨le_rfl, hW j⟩⟩ i hstable N hN
    (by rw [hp]; exact hzero)





























end ContinuousRectangleTilings

end

/-!
# Signed compact moves and protected core/rod palettes

Both directions of relocation retain the original endpoint runs.  The
geometric palette allows a different side of the local plane in each free
coordinate; the long run coordinate of a rod is never constrained or moved.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical













theorem SignedCompactMove.exact_owner_vector {d nearFactor gap : ℕ}
    (S : SignedCompactMove d) (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (P : Finset (Box d))
    (hB : ∀ j, S.base.lower j ≤ S.base.upper j) (H : HalfOpenLatticeBox d) :
    actualCarrierVector F x P (runGeometryCells S.target) H + S.correction F x P H =
      actualCarrierVector F x P (runGeometryCells S.source) H := by
  have h := compactRelocation_exact_owner_vector F x P S.base S.axis S.distance (hB S.axis) H
  cases hf : S.forward <;>
    simp only [SignedCompactMove.source, SignedCompactMove.target, SignedCompactMove.correction,
      SignedCompactMove.endpointRun, hf, Bool.false_eq_true, if_false, if_true]
  · linear_combination -h
  · linear_combination h

theorem SignedCompactMove.hull_nested {d : ℕ} (S : SignedCompactMove d)
    (stratum : HalfOpenLatticeBox d) (hs : S.source.IsNestedIn stratum)
    (ht : S.target.IsNestedIn stratum) : S.hull.IsNestedIn stratum := by
  have hb : S.base.IsNestedIn stratum := by
    cases hf : S.forward
    · simpa [SignedCompactMove.target, hf] using ht
    · simpa [SignedCompactMove.source, hf] using hs
  have hm : (S.base.translate (Pi.single S.axis (S.distance : ℤ))).IsNestedIn stratum := by
    cases hf : S.forward
    · simpa [SignedCompactMove.source, hf] using hs
    · simpa [SignedCompactMove.target, hf] using ht
  intro j
  by_cases hj : j = S.axis
  · subst j
    have h₀ := hb S.axis
    have h₁ := hm S.axis
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_same] at h₁
    simp only [SignedCompactMove.hull, compactRelocationHull, HalfOpenLatticeBox.axisSlab,
      Function.update_self]
    exact ⟨h₀.1, by omega, by omega⟩
  · simpa only [SignedCompactMove.hull, compactRelocationHull, HalfOpenLatticeBox.axisSlab,
      Function.update_of_ne hj] using hb j

theorem SignedCompactMove.endpointRun_nested {d : ℕ} (S : SignedCompactMove d)
    (stratum : HalfOpenLatticeBox d) (hs : S.source.IsNestedIn stratum)
    (ht : S.target.IsNestedIn stratum) (upper : Bool) :
    (S.endpointRun upper).IsNestedIn stratum := by
  have hb : ∀ j, S.base.lower j ≤ S.base.upper j := by
    cases hf : S.forward
    · have h : S.base.IsNestedIn stratum := by simpa [SignedCompactMove.target, hf] using ht
      exact fun j => (h j).2.1
    · have h : S.base.IsNestedIn stratum := by simpa [SignedCompactMove.source, hf] using hs
      exact fun j => (h j).2.1
  have hn := compactRelocationRun_nested_hull S.base S.axis S.distance upper hb
  have hh := S.hull_nested stratum hs ht
  intro j
  exact ⟨(hh j).1.trans (hn j).1, (hn j).2.1, (hn j).2.2.trans (hh j).2.2⟩

/-- Every integer displacement has a physical signed move with its literal
absolute length.  A negative displacement uses the final box as the sweep base. -/
theorem exists_signedCompactMove {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (z : ℤ) :
    ∃ S : SignedCompactMove d, S.axis = i ∧ S.distance = z.natAbs ∧
      S.source = B ∧ S.target = B.translate (Pi.single i z) := by
  by_cases hz : 0 ≤ z
  · let S : SignedCompactMove d := ⟨B, i, z.natAbs, true⟩
    have ha : (z.natAbs : ℤ) = z := by simp [abs_of_nonneg hz]
    refine ⟨S, rfl, rfl, rfl, ?_⟩
    simp only [S, SignedCompactMove.target, if_true, ha]
  · let S : SignedCompactMove d := ⟨B.translate (Pi.single i z), i, z.natAbs, false⟩
    have ha : (z.natAbs : ℤ) = -z := by
      simp [abs_of_neg (lt_of_not_ge hz)]
    refine ⟨S, rfl, rfl, ?_, rfl⟩
    apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases hj : j = i
    all_goals first
      | subst j; simp [S, SignedCompactMove.source, HalfOpenLatticeBox.translate, ha]
      | simp [S, SignedCompactMove.source, HalfOpenLatticeBox.translate, ha, hj]



theorem signedCompactPaletteStage_zero {d : ℕ} (B : HalfOpenLatticeBox d) (z : Site d) :
    signedCompactPaletteStage B z 0 = B := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [signedCompactPaletteStage, HalfOpenLatticeBox.translate]

theorem signedCompactPaletteStage_last {d : ℕ} (B : HalfOpenLatticeBox d) (z : Site d) :
    signedCompactPaletteStage B z d = B.translate z := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [signedCompactPaletteStage, HalfOpenLatticeBox.translate]

theorem signedCompactPaletteStage_step {d : ℕ} (B : HalfOpenLatticeBox d) (z : Site d)
    (i : Fin d) :
    signedCompactPaletteStage B z (i.val + 1) =
      (signedCompactPaletteStage B z i.val).translate (Pi.single i (z i)) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases hji : j = i
  all_goals first
    | subst j; simp [signedCompactPaletteStage, HalfOpenLatticeBox.translate]
    | have hval : j.val ≠ i.val := fun h => hji (Fin.ext h)
      simp only [signedCompactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply,
        Pi.single_eq_of_ne hji, zero_add]
      by_cases hj : j.val < i.val
      · simp only [if_pos hj, if_pos (show j.val < i.val + 1 by omega)]
      · simp only [if_neg hj, if_neg (show ¬ j.val < i.val + 1 by omega)]



/-- The output carries actual signed moves, not just a final placement. -/
theorem exists_signedCompactPaletteChain {d : ℕ} (B stratum : HalfOpenLatticeBox d)
    (z : Site d) (hB : B.IsNestedIn stratum) (hLast : (B.translate z).IsNestedIn stratum) :
    ∃ move : Fin d → SignedCompactMove d,
      (∀ i, (move i).axis = i ∧ (move i).distance = (z i).natAbs ∧
        (move i).source = signedCompactPaletteStage B z i.val ∧
        (move i).target = signedCompactPaletteStage B z (i.val + 1)) ∧
      (∀ i, (move i).hull.IsNestedIn stratum ∧
        ∀ upper, ((move i).endpointRun upper).IsNestedIn stratum) := by
  have hex (i : Fin d) := exists_signedCompactMove (signedCompactPaletteStage B z i.val) i (z i)
  choose move ha hd hs ht using hex
  have htarget (i : Fin d) : (move i).target = signedCompactPaletteStage B z (i.val + 1) :=
    (ht i).trans (signedCompactPaletteStage_step B z i).symm
  refine ⟨move, fun i => ⟨ha i, hd i, hs i, htarget i⟩, ?_⟩
  intro i
  have hsource : (move i).source.IsNestedIn stratum :=
    (hs i).symm ▸ signedCompactPaletteStage_nested B stratum z hB hLast i.val
  have hdest : (move i).target.IsNestedIn stratum :=
    (htarget i).symm ▸ signedCompactPaletteStage_nested B stratum z hB hLast (i.val + 1)
  exact ⟨(move i).hull_nested stratum hsource hdest,
    fun upper => (move i).endpointRun_nested stratum hsource hdest upper⟩

theorem signedCompactPaletteChain_exact_owner_vector {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d))
    (B stratum : HalfOpenLatticeBox d) (z : Site d) (hB : B.IsNestedIn stratum)
    (hLast : (B.translate z).IsNestedIn stratum) (move : Fin d → SignedCompactMove d)
    (hs : ∀ i, (move i).source = signedCompactPaletteStage B z i.val)
    (ht : ∀ i, (move i).target = signedCompactPaletteStage B z (i.val + 1))
    (H : HalfOpenLatticeBox d) :
    actualCarrierVector F x P (runGeometryCells (B.translate z)) H +
      (∑ i : Fin d, (move i).correction F x P H) =
        actualCarrierVector F x P (runGeometryCells B) H := by
  let Q (k : ℕ) := actualCarrierVector F x P (runGeometryCells (signedCompactPaletteStage B z k)) H
  have hc (i : Fin d) : (move i).correction F x P H = Q i.val - Q (i.val + 1) := by
    have hn : (move i).base.IsNestedIn stratum := by
      cases hf : (move i).forward
      · have h : (move i).target.IsNestedIn stratum :=
          (ht i).symm ▸ signedCompactPaletteStage_nested B stratum z hB hLast (i.val + 1)
        simpa [SignedCompactMove.target, hf] using h
      · have h : (move i).source.IsNestedIn stratum :=
          (hs i).symm ▸ signedCompactPaletteStage_nested B stratum z hB hLast i.val
        simpa [SignedCompactMove.source, hf] using h
    have h := (move i).exact_owner_vector F x P (fun j => (hn j).2.1) H
    rw [hs i, ht i] at h
    change Q (i.val + 1) + (move i).correction F x P H = Q i.val at h
    exact eq_sub_of_add_eq' h
  simp_rw [hc]
  have hsum : (∑ i : Fin d, (Q i.val - Q (i.val + 1))) = Q 0 - Q d := by
    simpa only [Finset.sum_range_sub'] using
      (Fin.sum_univ_eq_sum_range (fun k : ℕ => Q k - Q (k + 1)) d)
  rw [hsum]
  simp only [Q, signedCompactPaletteStage_zero, signedCompactPaletteStage_last]
  abel

/-- Unlike a one-sided sweep, residue-correct placement works in either
direction.  The endpoint room is the only geometric capacity assumption. -/
theorem exists_signedCompactPalettePlacement {d : ℕ} (M : ℕ) (hM : 0 < M)
    (B stratum : HalfOpenLatticeBox d) (cuts : Finset (Fin d)) (hB : B.IsNestedIn stratum)
    (origin : Site d) (pitch clearance : ℤ) (slot : ℕ) (hClearance : 0 ≤ clearance)
    (hWidth : ∀ i ∉ cuts, B.upper i - B.lower i + (M : ℤ) + clearance ≤ pitch)
    (hLower : ∀ i ∉ cuts, stratum.lower i + clearance ≤ origin i + (slot : ℤ) * pitch)
    (hUpper : ∀ i ∉ cuts, origin i + ((slot : ℤ) + 1) * pitch ≤ stratum.upper i) :
    ∃ z : Site d, (∀ i ∈ cuts, z i = 0) ∧ (∀ i, (M : ℤ) ∣ z i) ∧
      (B.translate z).IsNestedIn stratum ∧
      (∀ i ∉ cuts, (B.translate z).lower i = residueLaneStart M (origin i) pitch (B.lower i) slot ∧
        origin i + (slot : ℤ) * pitch ≤ (B.translate z).lower i ∧
        (B.translate z).upper i + clearance ≤ origin i + ((slot : ℤ) + 1) * pitch) ∧
      ∃ move : Fin d → SignedCompactMove d,
        (∀ i, (move i).axis = i ∧ (move i).distance = (z i).natAbs ∧
          (move i).source = signedCompactPaletteStage B z i.val ∧
          (move i).target = signedCompactPaletteStage B z (i.val + 1)) ∧
        (∀ i, (move i).hull.IsNestedIn stratum ∧
          ∀ upper, ((move i).endpointRun upper).IsNestedIn stratum) := by
  let z : Site d := fun i => if i ∈ cuts then 0 else
    residueLaneStart M (origin i) pitch (B.lower i) slot - B.lower i
  have hcut (i : Fin d) (hi : i ∈ cuts) : z i = 0 := by simp [z, hi]
  have hfree (i : Fin d) (hi : i ∉ cuts) :
      (B.translate z).lower i = residueLaneStart M (origin i) pitch (B.lower i) slot ∧
        origin i + (slot : ℤ) * pitch ≤ (B.translate z).lower i ∧
        (B.translate z).upper i + clearance ≤ origin i + ((slot : ℤ) + 1) * pitch := by
    have h := residueLaneStart_spec M hM (origin i) pitch (B.lower i) slot
    have hw := hWidth i hi
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, z, if_neg hi]
    rw [add_mul, one_mul]
    exact ⟨by omega, by omega, by omega⟩
  have hdiv (i : Fin d) : (M : ℤ) ∣ z i := by
    by_cases hi : i ∈ cuts
    · simp [hcut i hi]
    · have h := (residueLaneStart_spec M hM (origin i) pitch (B.lower i) slot).2.2.symm.dvd
      simpa [z, hi] using h
  have hn : (B.translate z).IsNestedIn stratum := by
    intro i
    by_cases hi : i ∈ cuts
    · simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, hcut i hi, zero_add] using hB i
    · have hf := hfree i hi
      have hl := hLower i hi
      have hu := hUpper i hi
      have hw := (hB i).2.1
      change stratum.lower i ≤ z i + B.lower i ∧ z i + B.lower i ≤ z i + B.upper i ∧
        z i + B.upper i ≤ stratum.upper i
      simp only [HalfOpenLatticeBox.translate, Pi.add_apply] at hf
      exact ⟨by omega, by omega, by omega⟩
  exact ⟨z, hcut, hdiv, hn, hfree, exists_signedCompactPaletteChain B stratum z hB hn⟩



end ContinuousRectangleTilings

end

/-!
# Geometric separation of core packets and literal face rods

Private indices are used simultaneously in every bounded free coordinate.
This includes two rods whose face and run directions are exchanged.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem protectedLaneLower_step (center pitch clearance : ℤ) (hp : 0 ≤ pitch)
    {s t : ℕ} (hst : s < t) :
    protectedLaneLower center pitch clearance s true + pitch ≤
        protectedLaneLower center pitch clearance t true ∧
      protectedLaneLower center pitch clearance t false + pitch ≤
        protectedLaneLower center pitch clearance s false := by
  have hst' : (s : ℤ) + 1 ≤ (t : ℤ) := by omega
  have hm := mul_le_mul_of_nonneg_right hst' hp
  simp only [protectedLaneLower, if_true, Bool.false_eq_true, if_false]
  constructor <;> nlinarith

theorem InProtectedLane.separated_of_ne_slot {d : ℕ} {B C : HalfOpenLatticeBox d}
    {center : Site d} {pitch clearance : ℤ} {s t : ℕ} {positive negative : Bool} {i : Fin d}
    (hB : InProtectedLane B center pitch clearance s positive i)
    (hC : InProtectedLane C center pitch clearance t negative i)
    (hp : 0 ≤ pitch) (hc : 0 ≤ clearance) (hst : s ≠ t) : B.SeparatedOnAxis C i := by
  have hs : 0 ≤ (s : ℤ) * pitch := mul_nonneg (Nat.cast_nonneg _) hp
  have ht : 0 ≤ (t : ℤ) * pitch := mul_nonneg (Nat.cast_nonneg _) hp
  rcases hB with ⟨hBl, hBu⟩
  rcases hC with ⟨hCl, hCu⟩
  cases positive <;> cases negative
  · rcases lt_or_gt_of_ne hst with h | h
    · have hh := (protectedLaneLower_step (center i) pitch clearance hp h).2
      exact Or.inr (hCu.trans (hh.trans hBl))
    · have hh := (protectedLaneLower_step (center i) pitch clearance hp h).2
      exact Or.inl (hBu.trans (hh.trans hCl))
  · simp only [protectedLaneLower, Bool.false_eq_true, if_false, if_true] at hBl hBu hCl hCu
    exact Or.inl (by nlinarith)
  · simp only [protectedLaneLower, Bool.false_eq_true, if_false, if_true] at hBl hBu hCl hCu
    exact Or.inr (by nlinarith)
  · rcases lt_or_gt_of_ne hst with h | h
    · have hh := (protectedLaneLower_step (center i) pitch clearance hp h).1
      exact Or.inl (hBu.trans (hh.trans hCl))
    · have hh := (protectedLaneLower_step (center i) pitch clearance hp h).1
      exact Or.inr (hCu.trans (hh.trans hBl))

theorem tube_separated_from_protectedLane {d : ℕ} {B C : HalfOpenLatticeBox d}
    {center : Site d} {extent pitch clearance : ℤ} {slot : ℕ} {side : Bool} {i : Fin d}
    (hB : center i - extent ≤ B.lower i ∧ B.upper i ≤ center i + extent)
    (hC : InProtectedLane C center pitch clearance slot side i)
    (hp : 0 ≤ pitch) (hclear : extent ≤ clearance) : B.SeparatedOnAxis C i := by
  have hs : 0 ≤ (slot : ℤ) * pitch := mul_nonneg (Nat.cast_nonneg _) hp
  rcases hC with ⟨hCl, hCu⟩
  cases side
  · simp only [protectedLaneLower, Bool.false_eq_true, if_false] at hCl hCu
    exact Or.inr (by nlinarith [hB.1])
  · simp only [protectedLaneLower, if_true] at hCl hCu
    exact Or.inl (by nlinarith [hB.2])

















/-- Endpoint padding survives each literal correction; no sweep-through
placement or cancellation of a physical correction is used. -/
theorem SignedCompactMove.endpointRun_padded {d : ℕ} (S : SignedCompactMove d)
    (stratum : HalfOpenLatticeBox d) (padding : ℤ)
    (hs : BoxEndpointsPadded S.source stratum padding)
    (ht : BoxEndpointsPadded S.target stratum padding) (upper : Bool) :
    BoxEndpointsPadded (S.endpointRun upper) stratum padding := by
  have hb : BoxEndpointsPadded S.base stratum padding := by
    cases hf : S.forward
    · simpa [SignedCompactMove.target, hf] using ht
    · simpa [SignedCompactMove.source, hf] using hs
  have hm : BoxEndpointsPadded (S.base.translate (Pi.single S.axis (S.distance : ℤ))) stratum padding := by
    cases hf : S.forward
    · simpa [SignedCompactMove.source, hf] using hs
    · simpa [SignedCompactMove.target, hf] using ht
  intro i
  by_cases hi : i = S.axis
  · subst i
    have hb' := hb S.axis
    have hm' := hm S.axis
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_same] at hm'
    cases upper <;>
      simp only [SignedCompactMove.endpointRun, compactRelocationRun, Bool.false_eq_true,
        if_false, if_true, HalfOpenLatticeBox.axisSlab, Function.update_self]
    · exact ⟨hb'.1, by simpa [add_comm] using hm'.1⟩
    · exact ⟨hb'.2, by simpa [add_comm] using hm'.2⟩
  · simpa only [SignedCompactMove.endpointRun, compactRelocationRun,
      HalfOpenLatticeBox.axisSlab, Function.update_of_ne hi] using hb i

end ContinuousRectangleTilings

end

/-!
# Constructing protected cores with literal corrections

Private palette placement is derived from endpoint room.  The result retains
the signed physical moves, their sweep boxes, both endpoint runs, and their
boundary padding.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem signedCompactPaletteStage_padded {d : ℕ} (B stratum : HalfOpenLatticeBox d)
    (z : Site d) (padding : ℤ) (hB : BoxEndpointsPadded B stratum padding)
    (hLast : BoxEndpointsPadded (B.translate z) stratum padding) (k : ℕ) :
    BoxEndpointsPadded (signedCompactPaletteStage B z k) stratum padding := by
  intro i
  by_cases hi : i.val < k
  · simpa only [signedCompactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply,
      if_pos hi] using hLast i
  · simpa only [signedCompactPaletteStage, HalfOpenLatticeBox.translate, Pi.add_apply,
      if_neg hi, zero_add] using hB i



theorem ProtectedCoreRelocation.exact_owner_vector {M nearFactor gap : ℕ}
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (hB : B.IsNestedIn stratum) (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P (runGeometryCells (B.translate T.shift)) H +
      (∑ i : Fin 4, (T.move i).correction F x P H) =
        actualCarrierVector F x P (runGeometryCells B) H :=
  signedCompactPaletteChain_exact_owner_vector F x P B stratum T.shift hB T.nested
    T.move T.source T.target H



theorem ProtectedCoreRelocation.cut_endpoints {M : ℕ}
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot)
    (i : Fin 4) (hi : i ∈ cuts) :
    (B.translate T.shift).lower i = B.lower i ∧ (B.translate T.shift).upper i = B.upper i := by
  simp only [HalfOpenLatticeBox.translate, Pi.add_apply, T.fixed i hi, zero_add, and_self]

theorem exists_protectedCoreRelocation (M : ℕ) (hM : 0 < M)
    (B stratum : HalfOpenLatticeBox 4) (center : Site 4) (cuts : Finset (Fin 4))
    (extent pitch clearance padding : ℤ) (slot : ℕ) (side : Fin 4 → Bool)
    (hB : B.IsNestedIn stratum) (hPad : BoxEndpointsPadded B stratum padding) (hp : 0 ≤ padding)
    (hTube : ∀ i ∈ cuts, center i - extent ≤ B.lower i ∧ B.upper i ≤ center i + extent)
    (hWidth : ∀ i ∉ cuts, B.upper i - B.lower i + (M : ℤ) + padding ≤ pitch)
    (hLower : ∀ i ∉ cuts, stratum.lower i + padding ≤
      protectedLaneLower (center i) pitch clearance slot (side i))
    (hUpper : ∀ i ∉ cuts,
      protectedLaneLower (center i) pitch clearance slot (side i) + pitch ≤ stratum.upper i) :
    Nonempty (ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot) := by
  let origin : Site 4 := fun i => protectedLaneLower (center i) pitch clearance slot (side i)
  obtain ⟨z, hfixed, hperiod, hnested, hfree, move, hmove, hsweep⟩ :=
    exists_signedCompactPalettePlacement M hM B stratum cuts hB origin pitch padding 0 hp
      hWidth (by simpa using hLower) (by simpa using hUpper)
  have hLane (i : Fin 4) (hi : i ∉ cuts) :
      origin i ≤ (B.translate z).lower i ∧ (B.translate z).upper i + padding ≤ origin i + pitch := by
    simpa only [Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul] using (hfree i hi).2
  have hPadded : BoxEndpointsPadded (B.translate z) stratum padding := by
    intro i
    by_cases hi : i ∈ cuts
    · simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, hfixed i hi, zero_add] using hPad i
    · have hl := hLower i hi
      have hu := hUpper i hi
      have hw := (hnested i).2.1
      have hf := hLane i hi
      change stratum.lower i + padding ≤ origin i at hl
      change origin i + pitch ≤ stratum.upper i at hu
      exact ⟨⟨Or.inr (by omega), Or.inr (by omega)⟩,
        ⟨Or.inr (by omega), Or.inr (by omega)⟩⟩
  have hPalette : ProtectedCorePalette (B.translate z) center extent pitch clearance cuts slot := by
    refine ⟨side, ?_, ?_⟩
    · intro i hi
      simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, hfixed i hi, zero_add] using hTube i hi
    · intro i hi
      have hf := hLane i hi
      change origin i ≤ (B.translate z).lower i ∧ (B.translate z).upper i ≤ origin i + pitch
      exact ⟨hf.1, by omega⟩
  refine ⟨⟨z, hfixed, hperiod, hnested, hPalette, hPadded,
    move, fun i => (hmove i).1, fun i => (hmove i).2.1,
    fun i => (hmove i).2.2.1, fun i => (hmove i).2.2.2,
    fun i => (hsweep i).1, fun i => (hsweep i).2, ?_⟩⟩
  intro i upper
  have hs : BoxEndpointsPadded (move i).source stratum padding := by
    rw [(hmove i).2.2.1]
    exact signedCompactPaletteStage_padded B stratum z padding hPad hPadded i.val
  have ht : BoxEndpointsPadded (move i).target stratum padding := by
    rw [(hmove i).2.2.2]
    exact signedCompactPaletteStage_padded B stratum z padding hPad hPadded (i.val + 1)
  exact (move i).endpointRun_padded stratum padding hs ht upper

end ContinuousRectangleTilings

end

/-!
# Actual finite endpoint atoms and full normal-owner strata

Atoms are cut by literal endpoints of nearby assigned coarse boxes. Their
positive widths are consequences of regulated level separation. The atom
containing a reference coordinate can be chosen inside that reference's
actual coarse owner, so its reach is at most three coarse scales.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical









theorem actualEndpointLevels_separated {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center : Site d) (hA : 2 * A ≤ nearFactor) (i : Fin d)
    {a b : ℤ} (ha : a ∈ actualEndpointLevels F x A center i)
    (hb : b ∈ actualEndpointLevels F x A center i) (hne : a ≠ b) :
    (gap : ℤ) < |a - b| := by
  obtain ⟨B, hB, ha⟩ := (mem_actualEndpointLevels F x A center i a).mp ha
  obtain ⟨C, hC, hb⟩ := (mem_actualEndpointLevels F x A center i b).mp hb
  obtain ⟨u, hu, huc⟩ := nearbyAssignedBoxes_site_witness F x A center hB
  obtain ⟨v, hv, hvc⟩ := nearbyAssignedBoxes_site_witness F x A center hC
  have hclose : CoordinateDistLE (nearFactor * F.scale) v u :=
    (hvc.triangle huc.symm).mono (by nlinarith)
  rw [← hu] at ha
  rw [← hv] at hb
  exact F.boxAt_levels_separated x hclose ha hb hne





theorem FiniteEndpointAtom.full_interval {levels : Finset ℤ} {lo hi lower upper point : ℤ}
    (h : FiniteEndpointAtom levels lo hi) (hl : lower ∈ levels) (hu : upper ∈ levels)
    (hpoint : lo ≤ point ∧ point < hi) (howner : lower ≤ point ∧ point < upper) :
    lower ≤ lo ∧ hi ≤ upper := by
  have h₁ := h.no_interior lower hl
  have h₂ := h.no_interior upper hu
  constructor <;> omega

theorem FiniteEndpointAtom.width_gt_gap {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center : Site d) (hA : 2 * A ≤ nearFactor) (i : Fin d) {lo hi : ℤ}
    (h : FiniteEndpointAtom (actualEndpointLevels F x A center i) lo hi) :
    (gap : ℤ) < hi - lo := by
  have hs := actualEndpointLevels_separated F x A center hA i h.lower_mem h.upper_mem (ne_of_lt h.positive)
  rw [abs_of_neg (sub_neg.mpr h.positive)] at hs
  omega







theorem ActualAtomicStratum.full_normal_owner_interval {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {B : HalfOpenLatticeBox d} {cuts : Finset (Fin d)}
    (S : ActualAtomicStratum F x B cuts) (i : Fin d) (hi : i ∉ cuts)
    {E : HalfOpenLatticeBox d} (hE : E ∈ actualCarrierSlots F x (runGeometryCells S.box)) :
    E.lower i ≤ S.box.lower i ∧ S.box.upper i ≤ E.upper i := by
  obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hE
  have hu' := (mem_runGeometryCells _ _).mp hu
  have hc := nearbyAssignedBoxes_mem F x 3 B.lower u (S.near u hu')
  rw [he] at hc
  have hl : E.lower i ∈ actualEndpointLevels F x 3 B.lower i :=
    (mem_actualEndpointLevels F x 3 B.lower i _).mpr ⟨_, hc, Or.inl rfl⟩
  have hh : E.upper i ∈ actualEndpointLevels F x 3 B.lower i :=
    (mem_actualEndpointLevels F x 3 B.lower i _).mpr ⟨_, hc, Or.inr rfl⟩
  have howner : E.lower i ≤ u i ∧ u i < E.upper i := by
    simpa only [he] using F.boxAt_contains x u i
  exact (S.free_atom i hi).full_interval hl hh (hu' i) howner

theorem ActualAtomicStratum.free_width_gt_gap {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {B : HalfOpenLatticeBox d} {cuts : Finset (Fin d)}
    (S : ActualAtomicStratum F x B cuts) (hnear : 6 ≤ nearFactor) (i : Fin d) (hi : i ∉ cuts) :
    (gap : ℤ) < S.box.upper i - S.box.lower i :=
  (S.free_atom i hi).width_gt_gap F x 3 B.lower hnear i









end ContinuousRectangleTilings

end

/-!
# Protected palette capacity from actual atomic strata

The finite number of private slots is chosen first. A regulated gap larger
than their total width supplies every free-coordinate room inequality.
Fatness of the original compact endpoints supplies the old boundary padding.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



theorem ActualAtomicStratum.private_slot_capacity {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {B : HalfOpenLatticeBox d} {cuts : Finset (Fin d)}
    (S : ActualAtomicStratum F x B cuts) (hnear : 6 ≤ nearFactor)
    (slots pitch clearance : ℕ) (hbudget : 2 * clearance + slots * pitch ≤ gap)
    (slot : Fin slots) (i : Fin d) (hi : i ∉ cuts) :
    S.box.lower i + (clearance : ℤ) ≤
        S.box.lower i + (clearance : ℤ) + (slot.val : ℤ) * (pitch : ℤ) ∧
      S.box.lower i + (clearance : ℤ) + ((slot.val : ℤ) + 1) * (pitch : ℤ) + (clearance : ℤ) ≤
        S.box.upper i :=
  private_slots_fit_interval _ _ gap slots pitch clearance (S.free_width_gt_gap hnear i hi) hbudget slot









end ContinuousRectangleTilings

end

/-!
# Actual compact sources and jointly indexed palette requests

Every selected compact core has a real incoming class code at the owner of
its literal lower corner. Finite decorations retain compact-component,
axis, endpoint and both directed edge indices. The original-run requests
use their own disjoint decoration. The potential family is allowed to
contain inactive codes; its actual density and continuous coloring remain
uniformly bounded.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical











theorem decoratedPaletteCode_injective {components vertices : ℕ} :
    Function.Injective (fun p : ℕ × JointPaletteDecoration components vertices =>
      decoratedPaletteCode p.1 p.2) := by
  intro a b h
  exact Encodable.encode_injective h





















end ContinuousRectangleTilings

end

/-!
# Global separation at actual, possibly different, coarse levels

The private palettes need not share a junction or a chart. Equal base levels
use distinct private indices; different actual base levels use regulated
separation. A common intersection supplies the required nearby-anchor bound.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem InProtectedLane.bounded_tube {d : ℕ} {B : HalfOpenLatticeBox d} {center : Site d}
    {slots pitch clearance s : ℕ} {side : Bool} {i : Fin d}
    (h : InProtectedLane B center (pitch : ℤ) (clearance : ℤ) s side i) (hs : s < slots) :
    center i - (paletteTubeRadius slots pitch clearance : ℤ) ≤ B.lower i ∧
      B.upper i ≤ center i + (paletteTubeRadius slots pitch clearance : ℤ) := by
  have hs' : (s : ℤ) + 1 ≤ (slots : ℤ) := by omega
  have hp : 0 ≤ (pitch : ℤ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_right hs' hp
  have hl : 0 ≤ (s : ℤ) * (pitch : ℤ) := mul_nonneg (Nat.cast_nonneg _) hp
  have hc : 0 ≤ (clearance : ℤ) := Nat.cast_nonneg _
  rcases h with ⟨hlo, hhi⟩
  simp only [paletteTubeRadius, Nat.cast_add, Nat.cast_mul]
  cases side <;> simp only [protectedLaneLower, Bool.false_eq_true, if_false, if_true] at hlo hhi
  all_goals constructor <;> nlinarith

theorem HalfOpenLatticeBox.separatedOnAxis_of_two_tubes {d : ℕ}
    {B C : HalfOpenLatticeBox d} (i : Fin d) (a b e₁ e₂ : ℤ)
    (hB : a - e₁ ≤ B.lower i ∧ B.upper i ≤ a + e₁)
    (hC : b - e₂ ≤ C.lower i ∧ C.upper i ≤ b + e₂)
    (hsep : e₁ + e₂ ≤ |a - b|) : B.SeparatedOnAxis C i := by
  by_cases hab : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hsep
    exact Or.inl (by omega)
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hab))] at hsep
    exact Or.inr (by omega)

theorem global_cut_lane_separated {d : ℕ} {B C : HalfOpenLatticeBox d} {a b : Site d}
    {extent slots pitch clearance gap s : ℕ} {side : Bool} {i : Fin d}
    (hB : a i - (extent : ℤ) ≤ B.lower i ∧ B.upper i ≤ a i + (extent : ℤ))
    (hC : InProtectedLane C b (pitch : ℤ) (clearance : ℤ) s side i)
    (hs : s < slots) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hsep : a i ≠ b i → (gap : ℤ) < |a i - b i|) : B.SeparatedOnAxis C i := by
  by_cases he : a i = b i
  · have hC' : InProtectedLane C a (pitch : ℤ) (clearance : ℤ) s side i := by
      simpa only [InProtectedLane, he] using hC
    exact tube_separated_from_protectedLane hB hC' (Nat.cast_nonneg _) (by exact_mod_cast hclear)
  · apply HalfOpenLatticeBox.separatedOnAxis_of_two_tubes i (a i) (b i)
      (extent : ℤ) (paletteTubeRadius slots pitch clearance : ℤ) hB (hC.bounded_tube hs)
    have hb : (extent : ℤ) + 2 * (paletteTubeRadius slots pitch clearance : ℤ) ≤ gap := by
      exact_mod_cast hbudget
    have hr : (0 : ℤ) ≤ paletteTubeRadius slots pitch clearance := Nat.cast_nonneg _
    have h := hsep he
    omega

theorem global_lane_lane_separated {d : ℕ} {B C : HalfOpenLatticeBox d} {a b : Site d}
    {extent slots pitch clearance gap s t : ℕ} {side₁ side₂ : Bool} {i : Fin d}
    (hB : InProtectedLane B a (pitch : ℤ) (clearance : ℤ) s side₁ i)
    (hC : InProtectedLane C b (pitch : ℤ) (clearance : ℤ) t side₂ i)
    (hs : s < slots) (ht : t < slots) (hst : s ≠ t)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hsep : a i ≠ b i → (gap : ℤ) < |a i - b i|) : B.SeparatedOnAxis C i := by
  by_cases he : a i = b i
  · have hC' : InProtectedLane C a (pitch : ℤ) (clearance : ℤ) t side₂ i := by
      simpa only [InProtectedLane, he] using hC
    exact hB.separated_of_ne_slot hC' (Nat.cast_nonneg _) (Nat.cast_nonneg _) hst
  · apply HalfOpenLatticeBox.separatedOnAxis_of_two_tubes i (a i) (b i)
      (paletteTubeRadius slots pitch clearance : ℤ) (paletteTubeRadius slots pitch clearance : ℤ)
      (hB.bounded_tube hs) (hC.bounded_tube ht)
    have hb : (extent : ℤ) + 2 * (paletteTubeRadius slots pitch clearance : ℤ) ≤ gap := by
      exact_mod_cast hbudget
    have he0 : (0 : ℤ) ≤ extent := Nat.cast_nonneg _
    have h := hsep he
    omega

theorem coreRodPalette_disjoint_of_level_separation
    {B C : HalfOpenLatticeBox 4} {a b : Site 4}
    {extent slots pitch clearance gap s t : ℕ} {kind₁ kind₂ : CoreRodPaletteKind}
    (hB : CoreRodPalette B a (extent : ℤ) (pitch : ℤ) (clearance : ℤ) s kind₁)
    (hC : CoreRodPalette C b (extent : ℤ) (pitch : ℤ) (clearance : ℤ) t kind₂)
    (hvalid : kind₂.IsProper) (hs : s < slots) (ht : t < slots) (hst : s ≠ t)
    (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hsep : ∀ i, a i ≠ b i → (gap : ℤ) < |a i - b i|) : Disjoint B.cells C.cells := by
  cases kind₁ with
  | core cuts₁ =>
    cases kind₂ with
    | core cuts₂ =>
      apply core_core_disjoint cuts₁ cuts₂ hvalid
      · intro i hi hj
        exact global_cut_lane_separated (hB.cut_tube i hi) (hC.free_lane i hj) ht hclear hbudget (hsep i)
      · intro i hi hj
        exact global_lane_lane_separated (hB.free_lane i hi) (hC.free_lane i hj) hs ht hst hbudget (hsep i)
    | rod face run =>
      apply core_rod_disjoint cuts₁ face run
      · intro i hi hf hr
        exact global_cut_lane_separated (hB.cut_tube i hi) (hC.free_lane i hf hr) ht hclear hbudget (hsep i)
      · intro i hi hf hr
        exact global_lane_lane_separated (hB.free_lane i hi) (hC.free_lane i hf hr) hs ht hst hbudget (hsep i)
  | rod face₁ run₁ =>
    cases kind₂ with
    | core cuts₂ =>
      apply Disjoint.symm
      apply core_rod_disjoint cuts₂ face₁ run₁
      · intro i hi hf hr
        apply global_cut_lane_separated (hC.cut_tube i hi) (hB.free_lane i hf hr) hs hclear hbudget
        intro hne
        simpa only [abs_sub_comm] using hsep i hne.symm
      · intro i hi hf hr
        apply global_lane_lane_separated (hC.free_lane i hi) (hB.free_lane i hf hr) ht hs hst.symm hbudget
        intro hne
        simpa only [abs_sub_comm] using hsep i hne.symm
    | rod face₂ run₂ =>
      apply rod_rod_disjoint face₁ run₁ face₂ run₂
      · intro hf hr
        exact global_cut_lane_separated hB.face_tube (hC.free_lane face₁ hf hr) ht hclear hbudget (hsep face₁)
      · intro i hf hr hf' hr'
        exact global_lane_lane_separated (hB.free_lane i hf hr) (hC.free_lane i hf' hr') hs ht hst hbudget (hsep i)

theorem actualEndpointLevels_pair_separated {d nearFactor gap A C : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (p q : Site d)
    (hpq : CoordinateDistLE (C * F.scale) q p) (hfactor : 2 * A + C ≤ nearFactor)
    (i : Fin d) {a b : ℤ} (ha : a ∈ actualEndpointLevels F x A p i)
    (hb : b ∈ actualEndpointLevels F x A q i) (hne : a ≠ b) : (gap : ℤ) < |a - b| := by
  obtain ⟨B, hB, ha⟩ := (mem_actualEndpointLevels F x A p i a).mp ha
  obtain ⟨D, hD, hb⟩ := (mem_actualEndpointLevels F x A q i b).mp hb
  obtain ⟨u, hu, hup⟩ := nearbyAssignedBoxes_site_witness F x A p hB
  obtain ⟨v, hv, hvq⟩ := nearbyAssignedBoxes_site_witness F x A q hD
  have hclose : CoordinateDistLE (nearFactor * F.scale) v u :=
    (hvq.triangle (hpq.triangle hup.symm)).mono (by nlinarith)
  rw [← hu] at ha
  rw [← hv] at hb
  exact F.boxAt_levels_separated x hclose ha hb hne

/-- Local private-index coloring and the actual endpoint predicate imply
global geometric disjointness, with no common-center hypothesis. -/
theorem actual_coreRodPalette_disjoint
    {nearFactor gap A R extent slots pitch clearance s t : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {B C : HalfOpenLatticeBox 4} {a b p q : Site 4} {kind₁ kind₂ : CoreRodPaletteKind}
    (hB : CoreRodPalette B a (extent : ℤ) (pitch : ℤ) (clearance : ℤ) s kind₁)
    (hC : CoreRodPalette C b (extent : ℤ) (pitch : ℤ) (clearance : ℤ) t kind₂)
    (hvalid : kind₂.IsProper) (hs : s < slots) (ht : t < slots)
    (hlevelsB : ∀ i, a i ∈ actualEndpointLevels F x A p i)
    (hlevelsC : ∀ i, b i ∈ actualEndpointLevels F x A q i)
    (hnearB : ∀ z ∈ B.cells, CoordinateDistLE (R * F.scale) z p)
    (hnearC : ∀ z ∈ C.cells, CoordinateDistLE (R * F.scale) z q)
    (hindices : CoordinateDistLE ((2 * R) * F.scale) q p → s ≠ t)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap) :
    Disjoint B.cells C.cells := by
  apply Set.disjoint_left.mpr
  intro z hzB hzC
  have hpq : CoordinateDistLE ((2 * R) * F.scale) q p :=
    ((hnearC z hzC).symm.triangle (hnearB z hzB)).mono (by nlinarith)
  have hsep (i : Fin 4) (hne : a i ≠ b i) : (gap : ℤ) < |a i - b i| :=
    actualEndpointLevels_pair_separated F x p q hpq hfactor i (hlevelsB i) (hlevelsC i) hne
  exact Set.disjoint_left.mp (coreRodPalette_disjoint_of_level_separation hB hC hvalid hs ht
    (hindices hpq) hclear hbudget hsep) hzB hzC

end ContinuousRectangleTilings

end

/-!
# Actual global positive palette unions

Physical packet data carry literal endpoint witnesses and an actual support
bound. Regulated level separation and local private indices then derive
global disjointness and the exact entire owner vector of every finite union.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical





theorem ActualProtectedPositivePacket.disjoint_region {nearFactor gap A R extent slots pitch clearance s t : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {p q : Site 4} {kind₁ kind₂ : CoreRodPaletteKind}
    (S : ActualProtectedPositivePacket F x P A R extent pitch clearance p s kind₁)
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance q t kind₂)
    (hvalid : kind₂.IsProper) (hs : s < slots) (ht : t < slots)
    (hindices : CoordinateDistLE ((2 * R) * F.scale) q p → s ≠ t)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap) :
    Disjoint S.region T.region := by
  apply Finset.disjoint_left.mpr
  intro z hzS hzT
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hzS
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp hzT
  exact Set.disjoint_left.mp (actual_coreRodPalette_disjoint F x (S.packet.palette k) (T.packet.palette l)
    hvalid hs ht S.levels T.levels (S.near k) (T.near l) hindices hfactor hclear hbudget)
    (((S.packet.box k).mem_finsetCells_iff z).mp hk) (((T.packet.box l).mem_finsetCells_iff z).mp hl)











end ContinuousRectangleTilings

end

/-!
# Private palette placement of actual compact replacement components

The actual atomic-stratum width gives room for every bounded private
index. Zero boundary contact is retained throughout all literal correction
runs. The original owner vector is kept as a literal correction identity.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_actual_core_placement_of_padded_stratum
    {nearFactor gap padding extent slots pitch clearance M : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (S : ActualAtomicStratum F x B (actualCoreCuts F x B))
    (hnear : 6 ≤ nearFactor) (hM : 0 < M)
    (hbound : ∀ i, B.upper i - B.lower i ≤ (extent : ℤ))
    (hpad : BoxEndpointsPadded B S.box (padding : ℤ))
    (hbudget : 2 * clearance + slots * pitch ≤ gap) (hclear : padding ≤ clearance)
    (hroom : (extent : ℤ) + (M : ℤ) + (padding : ℤ) ≤ pitch) (slot : Fin slots) :
    ∃ junction : Site 4,
      (∀ i ∈ actualCoreCuts F x B, junction i ∈ actualEndpointLevels F x 3 B.lower i) ∧
      Nonempty (ProtectedCoreRelocation M B S.box (actualCorePaletteBase S junction)
        extent pitch clearance padding (actualCoreCuts F x B) slot.val) := by
  have hex (i : Fin 4) : ∃ level : ℤ, i ∈ actualCoreCuts F x B →
      level ∈ actualEndpointLevels F x 3 B.lower i ∧ B.lower i < level ∧ level < B.upper i := by
    by_cases hi : i ∈ actualCoreCuts F x B
    · obtain ⟨level, hl, hcross⟩ := (Finset.mem_filter.mp hi).2
      exact ⟨level, fun _ => ⟨hl, hcross⟩⟩
    · exact ⟨0, fun h => False.elim (hi h)⟩
  choose junction hjunction using hex
  refine ⟨junction, fun i hi => (hjunction i hi).1, ?_⟩
  apply exists_protectedCoreRelocation M hM B S.box (actualCorePaletteBase S junction)
    (actualCoreCuts F x B) extent pitch clearance padding slot.val (fun _ => true)
    S.nested hpad (Nat.cast_nonneg _)
  · intro i hi
    have hc := (hjunction i hi).2
    have hb := hbound i
    simp only [actualCorePaletteBase, if_pos hi]
    exact ⟨by omega, by omega⟩
  · intro i _
    have hb := hbound i
    omega
  · intro i hi
    have h := (S.private_slot_capacity hnear slots pitch clearance hbudget slot i hi).1
    have hc : (padding : ℤ) ≤ clearance := by exact_mod_cast hclear
    simp only [protectedLaneLower, if_true, actualCorePaletteBase, if_neg hi]
    omega
  · intro i hi
    have h := (S.private_slot_capacity hnear slots pitch clearance hbudget slot i hi).2
    have hc : (0 : ℤ) ≤ clearance := Nat.cast_nonneg _
    simp only [protectedLaneLower, if_true, actualCorePaletteBase, if_neg hi]
    simp only [add_mul, one_mul] at h
    omega

theorem ProtectedCoreRelocation.actual_packet_region
    {nearFactor gap M extent pitch clearance padding slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4} {cuts : Finset (Fin 4)}
    (S : ActualAtomicStratum F x B cuts) (junction : Site 4)
    (T : ProtectedCoreRelocation M B S.box (actualCorePaletteBase S junction)
      extent pitch clearance padding cuts slot)
    (hplane : ∀ i ∈ cuts, junction i ∈ actualEndpointLevels F x 3 B.lower i)
    (hTile : FiniteRegionTiling P (runGeometryCells B)) :
    (T.toActualProtectedPositivePacket_of_cut_levels S junction hplane hTile).region =
      runGeometryCells (B.translate T.shift) := by
  simp [ProtectedCoreRelocation.toActualProtectedPositivePacket_of_cut_levels,
    ActualProtectedPositivePacket.region, ProtectedCoreRelocation.toProtectedPositivePacket,
    ProtectedPositivePacket.region, runGeometryCells_eq_finsetCells_palette]



end ContinuousRectangleTilings

end

/-!
# Bounded private indices and coherent actual compact family placement

The component label is bounded before positions are chosen. The selected
placement retains its actual atomic stratum and all four literal signed
correction moves; summing those complete vectors keeps the signed source.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



theorem finiteSupportIndex_injective {ι : Type*} (S : Finset ι) (bound : ℕ) (h : S.card ≤ bound) :
    Function.Injective (finiteSupportIndex S bound h) := by
  intro j k he
  apply (Fintype.equivFin ↥S).injective
  apply Fin.ext
  exact congrArg (fun a : Fin bound => a.val) he



namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}



theorem packet_region (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot) :
    T.packet.region = runGeometryCells (B.translate T.placement.shift) :=
  T.placement.actual_packet_region T.stratum T.junction T.levels T.original_tiling

theorem exact_owner_vector (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P T.packet.region H +
      (∑ i : Fin 4, (T.placement.move i).correction F x P H) =
        actualCarrierVector F x P (runGeometryCells B) H := by
  rw [T.packet_region]
  exact T.placement.exact_owner_vector F x P T.stratum.nested H

end ActualPrivateCompactComponent

theorem exists_actual_private_compact_family
    {nearFactor gap padding extent slots pitch clearance M : ℕ} {P : Finset (Box 4)}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → Fin slots)
    (hnear : 6 ≤ nearFactor) (hM : 0 < M)
    (hbound : ∀ j ∈ S, ∀ i, (B j).upper i - (B j).lower i ≤ (extent : ℤ))
    (hminimum : ∀ j ∈ S, ∀ i, (padding : ℤ) ≤ (B j).upper i - (B j).lower i)
    (havoid : ∀ j ∈ S, ∀ i level, level ∈ actualEndpointLevels F x 3 (B j).lower i →
      ((B j).lower i = level ∨ (padding : ℤ) ≤ |(B j).lower i - level|) ∧
        ((B j).upper i = level ∨ (padding : ℤ) ≤ |(B j).upper i - level|))
    (hTile : ∀ j ∈ S, FiniteRegionTiling P (B j).finsetCells)
    (hstratum : ∀ j ∈ S, ∃ T : ActualAtomicStratum F x (B j) (actualCoreCuts F x (B j)),
      BoxEndpointsPadded (B j) T.box (padding : ℤ))
    (hbudget : 2 * clearance + slots * pitch ≤ gap) (hclear : padding ≤ clearance)
    (hroom : (extent : ℤ) + (M : ℤ) + (padding : ℤ) ≤ pitch) :
    ∃ T : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance
      (B j.val) (slot j).val,
      ∀ H, (∑ j : ↥S, (actualCarrierVector F x P (T j).packet.region H +
        (∑ i : Fin 4, ((T j).placement.move i).correction F x P H))) =
          ∑ j ∈ S, actualCarrierVector F x P (B j).finsetCells H := by
  have hex (j : ↥S) : Nonempty (ActualPrivateCompactComponent F x P M padding extent pitch clearance
      (B j.val) (slot j).val) := by
    obtain ⟨stratum, hpad⟩ := hstratum j.val j.property
    obtain ⟨g, hg, ⟨place⟩⟩ := exists_actual_core_placement_of_padded_stratum F x (B j.val) stratum
      hnear hM (hbound j.val j.property) hpad hbudget hclear hroom (slot j)
    refine ⟨⟨stratum, g, hg, place, ?_, hminimum j.val j.property,
      hbound j.val j.property, havoid j.val j.property⟩⟩
    rw [runGeometryCells_eq_finsetCells_palette]
    exact hTile j.val j.property
  let T (j : ↥S) := Classical.choice (hex j)
  refine ⟨T, ?_⟩
  intro H
  trans ∑ j : ↥S, actualCarrierVector F x P (runGeometryCells (B j.val)) H
  · exact Finset.sum_congr rfl (fun j _ => (T j).exact_owner_vector H)
  · simp_rw [runGeometryCells_eq_finsetCells_palette]
    exact Finset.sum_coe_sort S (fun j => actualCarrierVector F x P (B j).finsetCells H)



end ContinuousRectangleTilings

end

/-!
# Actual compact correction routing geometry

Every nonzero move is in a genuinely free stratum coordinate. Its sweep
has invariant actual normal-owner intervals, and its common routing slots
are bounded by the original component's radius-three actual atlas. These
are consequences of the real private placement rather than routing inputs.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}

theorem move_axis_free (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (i : Fin 4) (hD : 0 < (T.placement.move i).distance) :
    (T.placement.move i).axis ∉ actualCoreCuts F x B := by
  rw [T.placement.axis i]
  intro hi
  have hz := T.placement.fixed i hi
  have hd := T.placement.distance i
  rw [hz] at hd
  simp only [Int.natAbs_zero] at hd
  omega





theorem move_full_normal_owner_interval
    (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (i : Fin 4) (hD : 0 < (T.placement.move i).distance)
    {E : HalfOpenLatticeBox 4}
    (hE : E ∈ actualCarrierSlots F x (runGeometryCells (T.placement.move i).hull)) :
    E.lower (T.placement.move i).axis ≤ (T.placement.move i).hull.lower (T.placement.move i).axis ∧
      (T.placement.move i).hull.upper (T.placement.move i).axis ≤ E.upper (T.placement.move i).axis := by
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hE
  have hz' := (mem_runGeometryCells _ _).mp hz
  have hzS : z ∈ T.stratum.box.cells := by
    intro j
    have hn := T.placement.sweep i j
    exact ⟨hn.1.trans (hz' j).1, (hz' j).2.trans_le hn.2.2⟩
  have hES : E ∈ actualCarrierSlots F x (runGeometryCells T.stratum.box) :=
    Finset.mem_image.mpr ⟨z, (mem_runGeometryCells _ _).mpr hzS, he⟩
  have hfull := T.stratum.full_normal_owner_interval _ (T.move_axis_free i hD) hES
  have hn := T.placement.sweep i (T.placement.move i).axis
  exact ⟨hfull.1.trans hn.1, hn.2.2.trans hfull.2⟩

end ActualPrivateCompactComponent

end ContinuousRectangleTilings

end

/-!
# Bounded literal compact correction request labels

Every label retains the actual component, move axis, endpoint and both
common routing slots. Actual geometry bounds the alphabet before the
scale and positions are selected. The resulting decoration is the one
already admitted by the joint compact/original-run/correction coloring.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem boundedFintypeIndex_injective (α : Type*) [Fintype α] (bound : ℕ) (h : Fintype.card α ≤ bound) :
    Function.Injective (boundedFintypeIndex α bound h) := by
  intro x y he
  apply (Fintype.equivFin α).injective
  apply Fin.ext
  exact congrArg (fun k : Fin bound => k.val) he

theorem card_le_four_bool_square {α : Type*} [Fintype α] (N : ℕ)
    (f : α → Fin 4 × Bool × Fin N × Fin N) (hf : Function.Injective f) :
    Fintype.card α ≤ 8 * N ^ 2 := by
  calc
    _ ≤ Fintype.card (Fin 4 × Bool × Fin N × Fin N) := Fintype.card_le_of_injective f hf
    _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; ring







namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}



theorem correctionRequestCode_injective
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (hpos : ∀ j, B.lower j < B.upper j) : Function.Injective (C.correctionRequestCode hpos) := by
  rintro ⟨i, e, u, v⟩ ⟨j, f, w, z⟩ he
  have hi : i = j := congrArg (fun r => r.1) he
  subst j
  have he' : e = f := congrArg (fun r => r.2.1) he
  have hu := boundedFintypeIndex_injective _ _ (C.move_commonSlots_card_le i hpos)
    (congrArg (fun r => r.2.2.1) he)
  have hv := boundedFintypeIndex_injective _ _ (C.move_commonSlots_card_le i hpos)
    (congrArg (fun r => r.2.2.2) he)
  change u = w at hu
  change v = z at hv
  subst f
  subst w
  subst z
  rfl

theorem correctionRequest_card_le
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (hpos : ∀ j, B.lower j < B.upper j) :
    Fintype.card (ActualCompactCorrectionRequest C) ≤ 8 * (actualCoarseChartBound 4 3) ^ 2 := by
  exact card_le_four_bool_square _ (C.correctionRequestCode hpos) (C.correctionRequestCode_injective hpos)

end ActualPrivateCompactComponent



theorem actualCompactFamilyCorrectionCode_injective
    {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (T : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i) :
    Function.Injective (actualCompactFamilyCorrectionCode S B slot T bound hcard hpos) := by
  rintro ⟨j, r⟩ ⟨k, s⟩ he
  have hj : j = k := finiteSupportIndex_injective S bound hcard (congrArg (fun r => r.1) he)
  subst k
  have hr : r = s := (T j).correctionRequestCode_injective (hpos j.val j.property)
    (congrArg (fun r => r.2) he)
  subst s
  rfl





theorem actualCompactFamilyCorrectionDecoration_injective
    {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (T : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i) :
    Function.Injective (actualCompactFamilyCorrectionDecoration S B slot T bound hcard hpos) := by
  intro r s he
  exact actualCompactFamilyCorrectionCode_injective S B slot T bound hcard hpos
    (Sum.inr.inj (Sum.inr.inj he))

end ContinuousRectangleTilings

end

/-!
# Run-packet widths independent of private lane separation

The guard cancels from the two lane inequalities. Thus the bounded
transverse widths are at most `2*a*M`, even though private pitch and
separation are chosen later. Face halves retain their minimum depth.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical









/-- The minimum intersection width is controlled by genuine endpoint gaps,
including literal contact. No choice of the relative endpoint ordering is
assumed. -/
theorem fat_interval_intersection (lo hi a b width : ℤ)
    (hsrc : width ≤ hi - lo) (hown : width ≤ b - a)
    (hgap : (lo = b ∨ width ≤ |lo - b|) ∧ (hi = a ∨ width ≤ |hi - a|))
    (hne : max lo a < min hi b) : width ≤ min hi b - max lo a := by
  by_cases hl : lo ≤ a
  · rw [max_eq_right hl] at hne ⊢
    by_cases hu : hi ≤ b
    · rw [min_eq_left hu] at hne ⊢
      rcases hgap.2 with he | hg
      · omega
      · rw [abs_of_pos (by omega)] at hg
        exact hg
    · rw [min_eq_right (by omega)]
      exact hown
  · rw [max_eq_left (by omega)] at hne ⊢
    by_cases hu : hi ≤ b
    · rw [min_eq_left hu]
      exact hsrc
    · rw [min_eq_right (by omega)] at hne ⊢
      rcases hgap.1 with he | hg
      · omega
      · rw [abs_of_neg (by omega)] at hg
        omega

end ContinuousRectangleTilings

end

/-!
# Actual compact correction routes with arbitrary private packet indices

The selected common route lies in the fixed finite actual charge catalogue.
Every active endpoint/edge request may then use its independently colored
private slot. Actual geometry supplies the face witnesses and room; the
literal normal interval, coefficient sign and full owner vector persist.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}

theorem move_commonSlot_mem_chart
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (i : Fin 4) (hB : ∀ j, B.lower j < B.upper j)
    (E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis) :
    E.val ∈ nearbyAssignedBoxes F x 3 B.lower := by
  let move := C.placement.move i
  have hw : move.hull.lower move.axis < move.hull.upper move.axis := by
    have he := C.placement.move_base_width i move.axis
    have hp := hB move.axis
    have hd : (0 : ℤ) ≤ move.distance := Nat.cast_nonneg _
    simp only [SignedCompactMove.hull, compactRelocationHull, HalfOpenLatticeBox.axisSlab,
      Function.update_self]
    change move.base.upper move.axis - move.base.lower move.axis = _ at he
    omega
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp E.property
  have hzW := ((mem_literalSliceBox move.hull move.axis (move.hull.lower move.axis)
    ⟨le_rfl, hw⟩ z).mp ((mem_runGeometryCells _ _).mp hz)).1
  have hzS : z ∈ C.stratum.box.cells := by
    intro j
    have hn := C.placement.sweep i j
    exact ⟨hn.1.trans (hzW j).1, (hzW j).2.trans_le hn.2.2⟩
  exact he ▸ nearbyAssignedBoxes_mem F x 3 B.lower z (C.stratum.near z hzS)

theorem exists_correctionRouting_in_catalogue
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (R : ↥P) (hB : ∀ j, B.lower j < B.upper j)
    (hgrid : ∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j)
    (i : Fin 4) (hD : 0 < (C.placement.move i).distance) :
    let move := C.placement.move i
    let V := CommonIntervalSlot F x move.hull move.axis
    ∃ T : CommonIntervalOwnerRouting F x P move.hull move.axis (fun E : V => E.val),
      ∀ E H, T.weight E H ∈ actualRunWeightCatalogue P move.axis M (actualCoarseChartBound 4 3) := by
  let move := C.placement.move i
  have hbasePos (j : Fin 4) : move.base.lower j < move.base.upper j := by
    have he := C.placement.move_base_width i j
    have hp := hB j
    change move.base.upper j - move.base.lower j = _ at he
    omega
  have hbaseGrid (j : Fin 4) : (R.val j : ℤ) ∣ move.base.upper j - move.base.lower j := by
    rw [C.placement.move_base_width i j]
    exact hgrid j
  have hstable := normalOwnerInvariant_of_full_interval F x move.hull move.axis
    (fun E hE => C.move_full_normal_owner_interval i hD hE)
  exact exists_compactRelocation_commonRouting F x hP M hMpos hM move.base move.axis move.distance R
    hbasePos hbaseGrid hstable _ (C.move_commonSlots_card_le i hB)

end ActualPrivateCompactComponent

theorem exists_actual_private_compact_correction_routes
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) :
    ∃ K : ℕ, ∀ {nearFactor gap padding extent pitch clearance componentSlot slots guard : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
      (B : HalfOpenLatticeBox 4)
      (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
      (R : ↥P) (i : Fin 4),
      let move := C.placement.move i
      let V := CommonIntervalSlot F x move.hull move.axis
      (∀ j, B.lower j < B.upper j) →
      (∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) →
      0 < move.distance → 6 ≤ nearFactor → a * M ≤ gap →
      2 * clearance + slots * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch →
      ∃ T : CommonIntervalOwnerRouting F x P move.hull move.axis (fun E : V => E.val),
        (∀ D E, T.weight D E ∈ actualRunWeightCatalogue P move.axis M (actualCoarseChartBound 4 3)) ∧
        ∀ (endpoint : Bool) (D E : V), T.weight D E ≠ 0 → ∀ slot : Fin slots,
          ∃ face : Fin 4, face ≠ move.axis ∧
            ∃ packet : ActualProtectedPositivePacket F x P 3 6 (a * M) pitch clearance B.lower
              slot.val (.rod face move.axis), packet.packet.count ≤ K ∧
              (∀ k, (packet.packet.box k).lower move.axis = (move.endpointRun endpoint).lower move.axis ∧
                (packet.packet.box k).upper move.axis = (move.endpointRun endpoint).upper move.axis) ∧
              (∀ k j, j ≠ move.axis → (a : ℤ) ≤ (packet.packet.box k).upper j - (packet.packet.box k).lower j ∧
                (packet.packet.box k).upper j - (packet.packet.box k).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
              (∀ k, (a : ℤ) ≤ packet.center face - (packet.packet.box k).lower face ∧
                (a : ℤ) ≤ (packet.packet.box k).upper face - packet.center face) ∧
              (∀ k, FitsOrientedSharedFace D.val E.val face (packet.center face) (packet.packet.box k) ∨
                FitsOrientedSharedFace E.val D.val face (packet.center face) (packet.packet.box k)) ∧
              (Pairwise fun k l => (packet.packet.box k).SeparatedBy (packet.packet.box l) (guard : ℤ)) ∧
              ∀ H, actualCarrierVector F x P packet.region H = faceOwnerCharge E.val D.val H
                (projectedRunChargeMap P move.axis M (fun R hR => hM R hR move.axis)
                  ((move.endpointRun endpoint).lower move.axis) move.distance (C.placement.move_distance_dvd i)
                    (signedRunTransfer (relocationEndpointSign move.forward endpoint) (T.weight D E))) := by
  let alphabet (j : Fin 4) := actualRunWeightCatalogue P j M (actualCoarseChartBound 4 3)
  let signed (j : Fin 4) := alphabet j ∪ (alphabet j).image Neg.neg
  have hex (j : Fin 4) := hP.exists_privateRoutedEdgePalette_bound j M a hMpos ha haM hM (signed j)
  choose count gen using hex
  let K := ∑ j : Fin 4, count j
  have hle (j : Fin 4) : count j ≤ K := Finset.single_le_sum
    (fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) => Nat.zero_le _) (Finset.mem_univ j)
  refine ⟨K, ?_⟩
  intro nf gap padding extent pitch clearance componentSlot slots guard F x B C R i
  dsimp only
  intro hB hgrid hD hnear hextent hbudget hpitch
  let move := C.placement.move i
  obtain ⟨T, hcat⟩ := C.exists_correctionRouting_in_catalogue hP hMpos hM R hB hgrid i hD
  refine ⟨T, hcat, ?_⟩
  intro endpoint D E hDE slot
  let run := move.endpointRun endpoint
  let sign := relocationEndpointSign move.forward endpoint
  let c := signedRunTransfer sign (T.weight D E)
  have hsign (negate : Bool) : signedRunTransfer negate (T.weight D E) ∈ signed move.axis := by
    cases negate
    · exact Finset.mem_union_left _ (hcat D E)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, hcat D E, rfl⟩)
  have hc : c ∈ signed move.axis := hsign sign
  have hnc : -c ∈ signed move.axis := by
    cases hs : sign
    · simpa only [c, hs, signedRunTransfer, Bool.false_eq_true, if_false] using hsign true
    · simpa only [c, hs, signedRunTransfer, if_true, neg_neg] using hsign false
  have hb (j : Fin 4) : move.base.lower j < move.base.upper j := by
    have he := C.placement.move_base_width i j
    have hp := hB j
    change move.base.upper j - move.base.lower j = _ at he
    omega
  let Tr := T.compactRelocationRun (hb move.axis).le endpoint
  have hrange : run.upper move.axis = run.lower move.axis + (move.distance : ℤ) := by
    obtain ⟨hl, hu⟩ := compactRelocationRun_endpoints move.base move.axis move.distance endpoint
    exact hu.trans (congrArg (fun z : ℤ => z + (move.distance : ℤ)) hl.symm)
  have hDEr : Tr.weight D E ≠ 0 := hDE
  have hn : 1 ≤ nf * F.scale := by have hs := F.scale_pos; nlinarith
  have hpitch' : (count move.axis : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch := by
    have hh : (count move.axis : ℤ) ≤ K := by exact_mod_cast hle move.axis
    exact (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans hpitch
  obtain ⟨face, hface, packet, hcount, hnormal, hwidths, hdepths, hfits, hinternal, hcharge⟩ := gen move.axis F x B.lower run _ Tr D E hDEr
    (C.move_commonSlot_mem_chart i hB D) (C.move_commonSlot_mem_chart i hB E) c hc hnc
    move.distance (C.placement.move_distance_dvd i) hD hrange hn hextent hbudget hpitch' slot
  refine ⟨face, hface, packet, hcount.trans (hle move.axis), ?_, hwidths, hdepths, hfits, hinternal, hcharge⟩
  intro k
  exact ⟨(hnormal k).1, (hnormal k).2.trans hrange.symm⟩

end ContinuousRectangleTilings

end

/-!
# Selected actual positive compact correction families

Each component's real correction route is selected once. All its active
requests then use the prescribed private indices. The resulting actual
positive packets retain bounded request labels and literal endpoint runs,
and together with the relocated core preserve the complete original vector.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical















theorem differentAxis_ne (run : Fin 4) : differentAxis run ≠ run := by
  by_cases h : run = 0
  · subst run
    decide
  · simpa only [differentAxis, if_neg h] using Ne.symm h

theorem exists_actual_compact_positive_correction_family
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M a : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M) :
    ∃ K : ℕ, ∀ {nearFactor gap padding extent pitch clearance componentSlot slots guard : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
      (B : HalfOpenLatticeBox 4)
      (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
      (R : ↥P) (slot : ActualCompactCorrectionRequest C → Fin slots),
      (∀ j, B.lower j < B.upper j) → (∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) →
      6 ≤ nearFactor → a * M ≤ gap → 2 * clearance + slots * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch →
      ∃ route : ∀ i (_hD : 0 < (C.placement.move i).distance),
        CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
          (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val),
      ∃ chosen : ∀ r, ActualCompactCorrectionChoice C hM route a K r (slot r).val,
        (∀ r, (chosen r).internal_margin = guard) ∧
        ∀ H, actualCarrierVector F x P C.packet.region H +
          (∑ r : ActualCompactCorrectionRequest C, actualCarrierVector F x P (chosen r).packet.region H) =
            actualCarrierVector F x P (runGeometryCells B) H := by
  obtain ⟨K, gen⟩ := exists_actual_private_compact_correction_routes hP M a hMpos ha haM hM
  refine ⟨K, ?_⟩
  intro nf gap padding extent pitch clearance componentSlot slots guard F x B C R slot
    hB hgrid hnear hextent hbudget hpitch
  have hroutes i (hD : 0 < (C.placement.move i).distance) :=
    gen F x B C R i hB hgrid hD hnear hextent hbudget hpitch
  let route i hD := (hroutes i hD).choose
  have hex (r : ActualCompactCorrectionRequest C) :
      ∃ choice : ActualCompactCorrectionChoice C hM route a K r (slot r).val, choice.internal_margin = guard := by
    by_cases hD : 0 < (C.placement.move r.1).distance
    · by_cases hw : (route r.1 hD).weight r.2.2.1 r.2.2.2 ≠ 0
      · obtain ⟨face, hface, packet, hcount, hnormal, hwidths, hdepths, hfits, hinternal, hcharge⟩ :=
          (hroutes r.1 hD).choose_spec.2 r.2.1 r.2.2.1 r.2.2.2 hw (slot r)
        refine ⟨⟨face, hface, packet, hcount, hnormal, hwidths, hdepths, hfits, guard, hinternal, ?_, ?_⟩, rfl⟩
        · intro hn
          exact False.elim (hn (by simpa only [ActualCompactCorrectionActive, dif_pos hD] using hw))
        · intro H
          simpa only [actualCompactCorrectionRequestVector, dif_pos hD] using hcharge H
      · let packet := ActualProtectedPositivePacket.empty F x P 3 6 (a * M) pitch clearance B.lower
          (slot r).val (.rod (differentAxis (C.placement.move r.1).axis) (C.placement.move r.1).axis)
        refine ⟨⟨_, differentAxis_ne _, packet, Nat.zero_le _,
          (fun k => Fin.elim0 k), (fun k => Fin.elim0 k), (fun k => Fin.elim0 k), (fun k => Fin.elim0 k),
          guard, (fun k => Fin.elim0 k), fun _ => ActualProtectedPositivePacket.empty_region .., ?_⟩, rfl⟩
        intro H
        have hz : (route r.1 hD).weight r.2.2.1 r.2.2.2 = 0 := not_ne_iff.mp hw
        simp [packet, actualCompactCorrectionRequestVector, hD, hz, signedRunTransfer,
          actualCarrierVector, actualCarrierFragment, finiteRegionCharge, faceOwnerCharge]
    · let packet := ActualProtectedPositivePacket.empty F x P 3 6 (a * M) pitch clearance B.lower
        (slot r).val (.rod (differentAxis (C.placement.move r.1).axis) (C.placement.move r.1).axis)
      refine ⟨⟨_, differentAxis_ne _, packet, Nat.zero_le _,
        (fun k => Fin.elim0 k), (fun k => Fin.elim0 k), (fun k => Fin.elim0 k), (fun k => Fin.elim0 k),
        guard, (fun k => Fin.elim0 k), fun _ => ActualProtectedPositivePacket.empty_region .., ?_⟩, rfl⟩
      intro H
      simp [packet, actualCompactCorrectionRequestVector, hD, actualCarrierVector,
        actualCarrierFragment, finiteRegionCharge]
  let chosen r := (hex r).choose
  refine ⟨route, chosen, fun r => (hex r).choose_spec, ?_⟩
  apply C.positive_corrections_exact_owner_vector hM hB route
    (fun r => (chosen r).packet.region)
  · intro i hz r
    apply (chosen ⟨i, r⟩).inactive_empty
    simp [ActualCompactCorrectionActive, hz]
  · intro i hD endpoint D E hw
    apply (chosen ⟨i, endpoint, D, E⟩).inactive_empty
    simp [ActualCompactCorrectionActive, hD, hw]
  · intro i hD endpoint D E _ H
    simpa only [actualCompactCorrectionRequestVector, dif_pos hD] using
      (chosen ⟨i, endpoint, D, E⟩).charge H

end ContinuousRectangleTilings

end

/-!
# A genuine positive compact replacement union

The relocated core and independently colored literal correction requests
form an actual disjoint positive union. Actual geometry proves separation;
the complete union has exactly the original compact component's owner
vector, with no supplied balance identity or full placement assumption.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical





theorem ActualPrivateCompactComponent.correctionChoices_exact_owner_vector
    {nearFactor gap M padding extent pitch clearance componentSlot a K slots : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hB : ∀ j, B.lower j < B.upper j)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (slot : ActualCompactCorrectionRequest C → Fin slots)
    (chosen : ∀ r, ActualCompactCorrectionChoice C hM route a K r (slot r).val)
    (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P C.packet.region H +
      (∑ r : ActualCompactCorrectionRequest C, actualCarrierVector F x P (chosen r).packet.region H) =
        actualCarrierVector F x P (runGeometryCells B) H := by
  apply C.positive_corrections_exact_owner_vector hM hB route (fun r => (chosen r).packet.region)
  · intro i hz r
    apply (chosen ⟨i, r⟩).inactive_empty
    simp [ActualCompactCorrectionActive, hz]
  · intro i hD endpoint D E hw
    apply (chosen ⟨i, endpoint, D, E⟩).inactive_empty
    simp [ActualCompactCorrectionActive, hD, hw]
  · intro i hD endpoint D E _ H
    simpa only [actualCompactCorrectionRequestVector, dif_pos hD] using
      (chosen ⟨i, endpoint, D, E⟩).charge H



end ContinuousRectangleTilings

end

/-!
# Actual compact owner-fragment widths and finite hole counts

Original endpoint padding is retained against every actual chart plane,
including interior cut planes. Consequently every nonempty fragment of
the genuinely relocated compact carrier has its fixed physical minimum.
Its bounded side catalogue and the correction-carrier count precede `G`.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ActualPrivateCompactComponent.owner_fragment_widths
    {nearFactor gap M padding extent pitch clearance componentSlot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (owner : Site 4) (hpad : padding ≤ gap)
    (hne : ∃ z, z ∈ (B.translate C.placement.shift).cells ∧ z ∈ (F.boxAt x owner).cells) :
    ∀ i, (padding : ℤ) ≤
        (literalBoxIntersection (B.translate C.placement.shift) (F.boxAt x owner)).upper i -
          (literalBoxIntersection (B.translate C.placement.shift) (F.boxAt x owner)).lower i ∧
      (literalBoxIntersection (B.translate C.placement.shift) (F.boxAt x owner)).upper i -
          (literalBoxIntersection (B.translate C.placement.shift) (F.boxAt x owner)).lower i ≤ (extent : ℤ) := by
  obtain ⟨z, hzB, hzH⟩ := hne
  have hzS : z ∈ C.stratum.box.cells := by
    intro i
    have hn := C.placement.nested i
    exact ⟨hn.1.trans (hzB i).1, (hzB i).2.trans_le hn.2.2⟩
  have he : F.boxAt x z = F.boxAt x owner := F.boxAt_agrees_on_box x hzH
  have hHchart : F.boxAt x owner ∈ nearbyAssignedBoxes F x 3 B.lower :=
    he ▸ nearbyAssignedBoxes_mem F x 3 B.lower z (C.stratum.near z hzS)
  have hHS : F.boxAt x owner ∈ actualCarrierSlots F x (runGeometryCells C.stratum.box) :=
    Finset.mem_image.mpr ⟨z, (mem_runGeometryCells _ _).mpr hzS, he⟩
  intro i
  have hwidth : (B.translate C.placement.shift).upper i - (B.translate C.placement.shift).lower i =
      B.upper i - B.lower i := by
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    ring
  change (padding : ℤ) ≤ min ((B.translate C.placement.shift).upper i) ((F.boxAt x owner).upper i) -
      max ((B.translate C.placement.shift).lower i) ((F.boxAt x owner).lower i) ∧ _
  constructor
  · by_cases hi : i ∈ actualCoreCuts F x B
    · obtain ⟨hl, hu⟩ := C.placement.cut_endpoints i hi
      rw [hl, hu]
      have hLower : (F.boxAt x owner).lower i ∈ actualEndpointLevels F x 3 B.lower i :=
        (mem_actualEndpointLevels F x 3 B.lower i _).mpr ⟨_, hHchart, Or.inl rfl⟩
      have hUpper : (F.boxAt x owner).upper i ∈ actualEndpointLevels F x 3 B.lower i :=
        (mem_actualEndpointLevels F x 3 B.lower i _).mpr ⟨_, hHchart, Or.inr rfl⟩
      have hOwnWidth : (padding : ℤ) ≤ (F.boxAt x owner).upper i - (F.boxAt x owner).lower i := by
        have hp : (padding : ℤ) ≤ (gap : ℤ) := by exact_mod_cast hpad
        exact hp.trans (F.boxAt_width x owner i).1.le
      apply fat_interval_intersection _ _ _ _ _ (C.original_minimum i) hOwnWidth
        ⟨(C.original_padding i _ hUpper).1, (C.original_padding i _ hLower).2⟩
      have hz := hzB i
      rw [hl, hu] at hz
      have hz' := hzH i
      omega
    · have hf := C.stratum.full_normal_owner_interval i hi hHS
      have hn := C.placement.nested i
      rw [min_eq_left (hn.2.2.trans hf.2), max_eq_left (hf.1.trans hn.1), hwidth]
      exact C.original_minimum i
  · have hmin := min_le_left ((B.translate C.placement.shift).upper i) ((F.boxAt x owner).upper i)
    have hmax := le_max_left ((B.translate C.placement.shift).lower i) ((F.boxAt x owner).lower i)
    have hb := C.original_bound i
    change min _ _ - max _ _ ≤ (extent : ℤ)
    omega

theorem ActualPrivateCompactComponent.positive_family_carrier_count_le
    {nearFactor gap M padding extent pitch clearance componentSlot a K slots : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hB : ∀ j, B.lower j < B.upper j)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (slot : ActualCompactCorrectionRequest C → Fin slots)
    (chosen : ∀ r, ActualCompactCorrectionChoice C hM route a K r (slot r).val) :
    C.packet.packet.count + (∑ r : ActualCompactCorrectionRequest C, (chosen r).packet.packet.count) ≤
      1 + (8 * (actualCoarseChartBound 4 3) ^ 2) * K := by
  change 1 + (∑ r : ActualCompactCorrectionRequest C, (chosen r).packet.packet.count) ≤ _
  have hsum : (∑ r : ActualCompactCorrectionRequest C, (chosen r).packet.packet.count) ≤
      Fintype.card (ActualCompactCorrectionRequest C) * K := by
    calc
      _ ≤ ∑ _r : ActualCompactCorrectionRequest C, K := Finset.sum_le_sum (fun r _ => (chosen r).count_le)
      _ = _ := by simp
  exact Nat.add_le_add_left (hsum.trans (Nat.mul_le_mul_right K (C.correctionRequest_card_le hB))) 1

end ContinuousRectangleTilings

end

/-!
# Literal owner intersections of placed face-run packets

A packet box meets only its two actual face owners. Its designated run
interval is unchanged in either owner. The face depth and transverse
width metadata give the fixed physical minimum in every nonempty fragment.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem FitsOrientedSharedFace.intersecting_actual_owner
    {d nearFactor gap : ℕ} {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {D E B : HalfOpenLatticeBox d} {face : Fin d} {level : ℤ}
    (h : FitsOrientedSharedFace D E face level B)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (owner : Site d) (hne : ∃ z, z ∈ B.cells ∧ z ∈ (F.boxAt x owner).cells) :
    F.boxAt x owner = D ∨ F.boxAt x owner = E := by
  obtain ⟨z, hzB, hzH⟩ := hne
  have hz : F.boxAt x z = F.boxAt x owner := F.boxAt_agrees_on_box x hzH
  by_cases hl : z face < level
  · obtain ⟨u, hu⟩ := hD
    have hm := (h.owner_cells hzB).1 hl
    rw [← hu] at hm
    exact Or.inl (hz.symm.trans ((F.boxAt_agrees_on_box x hm).trans hu))
  · obtain ⟨u, hu⟩ := hE
    have hm := (h.owner_cells hzB).2 (by omega)
    rw [← hu] at hm
    exact Or.inr (hz.symm.trans ((F.boxAt_agrees_on_box x hm).trans hu))



end ContinuousRectangleTilings

end

/-!
# Actual palette clearance at coarse owner boundaries

Cut coordinates cross their displayed plane. Other bounded coordinates
lie in private lanes away from that plane. Distinct actual endpoint planes
are separated by the regulated gap, so clipping a carrier to an actual
owner leaves either contact or the prescribed medium boundary clearance.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem endpoint_gap_of_separated_plane (point center boundary radius guard gap : ℤ)
    (hp : |point - center| ≤ radius) (hs : gap < |boundary - center|)
    (hb : radius + guard ≤ gap) : guard ≤ |point - boundary| := by
  have ht := abs_sub_le boundary point center
  rw [abs_sub_comm boundary point] at ht
  omega

theorem clipped_boundary_gaps_of_endpoint_avoidance (lo hi a b guard : ℤ)
    (hl : lo = a ∨ guard ≤ |lo - a|) (hu : hi = b ∨ guard ≤ |hi - b|) :
    (max lo a = a ∨ guard ≤ max lo a - a) ∧
      (min hi b = b ∨ guard ≤ b - min hi b) := by
  constructor
  · by_cases h : lo ≤ a
    · exact Or.inl (max_eq_right h)
    · right
      rw [max_eq_left (by omega)]
      rcases hl with he | hl
      · omega
      · rw [abs_of_pos (show 0 < lo - a by omega)] at hl
        exact hl
  · by_cases h : b ≤ hi
    · exact Or.inl (min_eq_right h)
    · right
      rw [min_eq_left (by omega)]
      rcases hu with he | hu
      · omega
      · rw [abs_of_neg (by omega)] at hu
        omega

theorem centered_interval_clipped_boundary_gaps (lo hi center a b extent guard gap : ℤ)
    (htube : center - extent ≤ lo ∧ hi ≤ center + extent)
    (hcross : lo ≤ center ∧ center ≤ hi)
    (ha : a ≠ center → gap < |a - center|) (hb : b ≠ center → gap < |b - center|)
    (hbudget : extent + guard ≤ gap) :
    (max lo a = a ∨ guard ≤ max lo a - a) ∧
      (min hi b = b ∨ guard ≤ b - min hi b) := by
  have hlo : |lo - center| ≤ extent := abs_le.mpr ⟨by omega, by omega⟩
  have hhi : |hi - center| ≤ extent := abs_le.mpr ⟨by omega, by omega⟩
  constructor
  · by_cases he : a = center
    · exact Or.inl (by rw [he]; exact max_eq_right hcross.1)
    · exact (clipped_boundary_gaps_of_endpoint_avoidance lo hi a hi guard
        (Or.inr (endpoint_gap_of_separated_plane lo center a extent guard gap hlo (ha he) hbudget))
        (Or.inl rfl)).1
  · by_cases he : b = center
    · exact Or.inl (by rw [he]; exact min_eq_right hcross.2)
    · exact (clipped_boundary_gaps_of_endpoint_avoidance lo hi lo b guard
        (Or.inl rfl)
        (Or.inr (endpoint_gap_of_separated_plane hi center b extent guard gap hhi (hb he) hbudget))).2

theorem InProtectedLane.endpoint_distance {d : ℕ} {B : HalfOpenLatticeBox d} {center : Site d}
    {pitch clearance : ℕ} {slot : ℕ} {side : Bool} {i : Fin d}
    (h : InProtectedLane B center (pitch : ℤ) (clearance : ℤ) slot side i)
    (hordered : B.lower i ≤ B.upper i) :
    (clearance : ℤ) ≤ |B.lower i - center i| ∧ (clearance : ℤ) ≤ |B.upper i - center i| := by
  have hp : (0 : ℤ) ≤ pitch := Nat.cast_nonneg _
  have hc : (0 : ℤ) ≤ clearance := Nat.cast_nonneg _
  have hm : (0 : ℤ) ≤ (slot : ℤ) * pitch := mul_nonneg (Nat.cast_nonneg _) hp
  cases side <;> simp only [InProtectedLane, protectedLaneLower, Bool.false_eq_true, if_false, if_true] at h
  · constructor <;> rw [abs_of_nonpos (by nlinarith)] <;> nlinarith
  · constructor <;> rw [abs_of_nonneg (by nlinarith)] <;> nlinarith

theorem InProtectedLane.clipped_boundary_gaps {d : ℕ} {B : HalfOpenLatticeBox d} {center : Site d}
    {slots pitch clearance slot guard gap : ℕ} {side : Bool} {i : Fin d}
    (h : InProtectedLane B center (pitch : ℤ) (clearance : ℤ) slot side i) (hs : slot < slots)
    (hordered : B.lower i ≤ B.upper i) (hguard : guard ≤ clearance)
    (a b : ℤ) (ha : a ≠ center i → (gap : ℤ) < |a - center i|)
    (hb : b ≠ center i → (gap : ℤ) < |b - center i|)
    (hbudget : paletteTubeRadius slots pitch clearance + guard ≤ gap) :
    (max (B.lower i) a = a ∨ (guard : ℤ) ≤ max (B.lower i) a - a) ∧
      (min (B.upper i) b = b ∨ (guard : ℤ) ≤ b - min (B.upper i) b) := by
  have ht := h.bounded_tube hs
  have hl : |B.lower i - center i| ≤ (paletteTubeRadius slots pitch clearance : ℤ) :=
    abs_le.mpr ⟨by omega, by omega⟩
  have hu : |B.upper i - center i| ≤ (paletteTubeRadius slots pitch clearance : ℤ) :=
    abs_le.mpr ⟨by omega, by omega⟩
  have hd := h.endpoint_distance hordered
  have hg : (guard : ℤ) ≤ clearance := by exact_mod_cast hguard
  have hbudget' : (paletteTubeRadius slots pitch clearance : ℤ) + (guard : ℤ) ≤ gap := by exact_mod_cast hbudget
  apply clipped_boundary_gaps_of_endpoint_avoidance
  · by_cases he : a = center i
    · exact Or.inr (by simpa only [he] using hg.trans hd.1)
    · exact Or.inr (endpoint_gap_of_separated_plane _ _ _ _ _ _ hl (ha he) hbudget')
  · by_cases he : b = center i
    · exact Or.inr (by simpa only [he] using hg.trans hd.2)
    · exact Or.inr (endpoint_gap_of_separated_plane _ _ _ _ _ _ hu (hb he) hbudget')





theorem CoreRodPalette.cut_axis_tube {B : HalfOpenLatticeBox 4} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (h : CoreRodPalette B center extent pitch clearance slot kind) (i : Fin 4)
    (hi : kind.IsCutAxis i) : center i - extent ≤ B.lower i ∧ B.upper i ≤ center i + extent := by
  cases kind with
  | core cuts => exact h.cut_tube i hi
  | rod face run => cases hi; exact h.face_tube

theorem CoreRodPalette.free_axis_lane {B : HalfOpenLatticeBox 4} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (h : CoreRodPalette B center extent pitch clearance slot kind) (i : Fin 4)
    (hb : kind.IsBoundedAxis i) (hi : ¬ kind.IsCutAxis i) :
    ∃ side, InProtectedLane B center pitch clearance slot side i := by
  cases kind with
  | core cuts => exact ⟨h.side i, h.free_lane i hi⟩
  | rod face run => exact ⟨h.side i, h.free_lane i hi hb⟩

theorem ActualProtectedPositivePacket.bounded_axis_fragment_boundary_gaps
    {nearFactor gap A R extent pitch clearance slots slot guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (hs : slot < slots) (hfactor : 2 * (A + R) ≤ nearFactor)
    (hguard : guard ≤ clearance) (hcut : extent + guard ≤ gap)
    (hbudget : paletteTubeRadius slots pitch clearance + guard ≤ gap)
    (hcross : ∀ k i, kind.IsCutAxis i → (T.packet.box k).lower i ≤ T.center i ∧ T.center i ≤ (T.packet.box k).upper i)
    (k : Fin T.packet.count) (owner : Site 4)
    (hne : ∃ z, z ∈ (T.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells)
    (i : Fin 4) (hi : kind.IsBoundedAxis i) :
    let fragment := literalBoxIntersection (T.packet.box k) (F.boxAt x owner)
    (fragment.lower i = (F.boxAt x owner).lower i ∨
      (guard : ℤ) ≤ fragment.lower i - (F.boxAt x owner).lower i) ∧
    (fragment.upper i = (F.boxAt x owner).upper i ∨
      (guard : ℤ) ≤ (F.boxAt x owner).upper i - fragment.upper i) := by
  obtain ⟨z, hzB, hzH⟩ := hne
  have he : F.boxAt x z = F.boxAt x owner := F.boxAt_agrees_on_box x hzH
  have howner : F.boxAt x owner ∈ nearbyAssignedBoxes F x (A + R) anchor :=
    he ▸ nearbyAssignedBoxes_mem F x (A + R) anchor z ((T.near k z hzB).mono (by nlinarith))
  have hc := actualEndpointLevels_mono_radius F x anchor (show A ≤ A + R by omega) i (T.levels i)
  have hLower : (F.boxAt x owner).lower i ∈ actualEndpointLevels F x (A + R) anchor i :=
    (mem_actualEndpointLevels F x (A + R) anchor i _).mpr ⟨_, howner, Or.inl rfl⟩
  have hUpper : (F.boxAt x owner).upper i ∈ actualEndpointLevels F x (A + R) anchor i :=
    (mem_actualEndpointLevels F x (A + R) anchor i _).mpr ⟨_, howner, Or.inr rfl⟩
  have hl : (F.boxAt x owner).lower i ≠ T.center i → (gap : ℤ) < |(F.boxAt x owner).lower i - T.center i| :=
    fun hn => actualEndpointLevels_separated F x (A + R) anchor hfactor i hLower hc hn
  have hu : (F.boxAt x owner).upper i ≠ T.center i → (gap : ℤ) < |(F.boxAt x owner).upper i - T.center i| :=
    fun hn => actualEndpointLevels_separated F x (A + R) anchor hfactor i hUpper hc hn
  by_cases hci : kind.IsCutAxis i
  · apply centered_interval_clipped_boundary_gaps _ _ _ _ _ _ _ _
      ((T.packet.palette k).cut_axis_tube i hci) (hcross k i hci) hl hu
    exact_mod_cast hcut
  · obtain ⟨side, hLane⟩ := (T.packet.palette k).free_axis_lane i hi hci
    exact hLane.clipped_boundary_gaps hs (by have hz := hzB i; omega) hguard _ _ hl hu hbudget

end ContinuousRectangleTilings

end

/-!
# Fully admissible actual compact holes

The real crossing set and regulated endpoint separation identify the
displayed cut plane. Every actual nonempty compact owner fragment then
satisfies the terminal bounded-hole predicate, including all medium gaps.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem DirectionalHoleKind.requiredGap_le_medium {movie : Fin 4}
    (kind : DirectionalHoleKind movie) {g0 G : ℕ} (hG : g0 ≤ G) (i : Fin 4) :
    kind.requiredGap g0 G i ≤ G := by
  by_cases hi : i = movie
  · simpa only [requiredGap, if_pos hi] using hG
  · simp only [requiredGap, if_neg hi]
    cases kind with
    | bounded => exact le_rfl
    | movieLong => exact le_rfl
    | baseRun axis haxis =>
      change (if i = axis then g0 else G) ≤ G
      split_ifs <;> omega

theorem ActualPrivateCompactComponent.cut_axis_crosses_center
    {nearFactor gap M padding extent pitch clearance componentSlot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hnear : 6 ≤ nearFactor) (hextent : extent ≤ gap)
    (i : Fin 4) (hi : i ∈ actualCoreCuts F x B) :
    (B.translate C.placement.shift).lower i ≤ C.packet.center i ∧
      C.packet.center i ≤ (B.translate C.placement.shift).upper i := by
  obtain ⟨_, level, hl, hcross⟩ := Finset.mem_filter.mp hi
  have hj := C.levels i hi
  have ht := C.placement.palette.cut_tube i hi
  have hend := C.placement.cut_endpoints i hi
  simp only [actualCorePaletteBase, if_pos hi] at ht
  rw [hend.1, hend.2] at ht
  have he : level = C.junction i := by
    by_contra hn
    have hs := actualEndpointLevels_separated F x 3 B.lower hnear i hl hj hn
    have hb : (extent : ℤ) ≤ gap := by exact_mod_cast hextent
    have hdiff : |level - C.junction i| ≤ (extent : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    omega
  change (B.translate C.placement.shift).lower i ≤ actualCorePaletteBase C.stratum C.junction i ∧
    actualCorePaletteBase C.stratum C.junction i ≤ (B.translate C.placement.shift).upper i
  simp only [actualCorePaletteBase, if_pos hi]
  rw [hend.1, hend.2]
  constructor <;> omega

theorem ActualPrivateCompactComponent.directional_bounded_fragment
    {nearFactor gap M padding extent pitch clearance componentSlot slots g0 B0 G : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (movie : Fin 4) (terminal : ℕ) (owner : Site 4)
    (hne : ∃ z, z ∈ (B.translate C.placement.shift).cells ∧ z ∈ (F.boxAt x owner).cells)
    (hg0 : 0 < g0) (hmin : g0 ≤ padding) (hpadgap : padding ≤ gap) (hB0 : extent ≤ B0)
    (hs : componentSlot < slots) (hfactor : 12 ≤ nearFactor) (hG : g0 ≤ G)
    (hclear : G ≤ clearance) (hcut : extent + G ≤ gap)
    (hbudget : paletteTubeRadius slots pitch clearance + G ≤ gap) :
    DirectionalHoleAdmissible (F.boxAt x owner)
      (literalBoxIntersection (B.translate C.placement.shift) (F.boxAt x owner))
      movie terminal g0 B0 G .bounded := by
  have hw := C.owner_fragment_widths owner hpadgap hne
  have hmin' : (g0 : ℤ) ≤ padding := by exact_mod_cast hmin
  have hB0' : (extent : ℤ) ≤ B0 := by exact_mod_cast hB0
  have hg0' : (0 : ℤ) < g0 := by exact_mod_cast hg0
  refine ⟨?_, fun i => hmin'.trans (hw i).1, ?_, ?_⟩
  · intro i
    change (F.boxAt x owner).lower i ≤ max _ _ ∧ max _ _ ≤ min _ _ ∧ min _ _ ≤ (F.boxAt x owner).upper i
    have hwidth : (padding : ℤ) ≤ min ((B.translate C.placement.shift).upper i) ((F.boxAt x owner).upper i) -
      max ((B.translate C.placement.shift).lower i) ((F.boxAt x owner).lower i) := (hw i).1
    exact ⟨le_max_right _ _, by omega, min_le_right _ _⟩
  · exact fun i => (hw i).2.trans hB0'
  · have hcross : ∀ (k : Fin C.packet.packet.count) i, (CoreRodPaletteKind.core (actualCoreCuts F x B)).IsCutAxis i →
        (C.packet.packet.box k).lower i ≤ C.packet.center i ∧ C.packet.center i ≤ (C.packet.packet.box k).upper i := by
      intro k i hi
      exact C.cut_axis_crosses_center (by omega) (by omega) i hi
    intro i
    have hgaps := C.packet.bounded_axis_fragment_boundary_gaps hs hfactor hclear hcut hbudget hcross
      (0 : Fin 1) owner hne i trivial
    have hreq : ((DirectionalHoleKind.bounded : DirectionalHoleKind movie).requiredGap g0 G i : ℤ) ≤ G := by
      exact_mod_cast (DirectionalHoleKind.bounded : DirectionalHoleKind movie).requiredGap_le_medium hG i
    exact ⟨hgaps.1.imp id (fun h => hreq.trans h), hgaps.2.imp id (fun h => hreq.trans h)⟩

end ContinuousRectangleTilings

end

/-!
# Literal normal endpoint gaps for actual correction runs

The private compact move stays in a genuine free atom in its moving
coordinate. Actual endpoint-plane separation transfers its old padding
from that atom to every real common routing owner.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem FiniteEndpointAtom.padded_point_in_owner {levels : Finset ℤ} {lo hi : ℤ}
    (atom : FiniteEndpointAtom levels lo hi) (a b point : ℤ) (minimum padding gap : ℕ)
    (ha : a ∈ levels) (hb : b ∈ levels) (hcover : a ≤ lo ∧ hi ≤ b)
    (hpad : EndpointBoundaryPadded lo hi (padding : ℤ) point)
    (hmin : minimum ≤ padding) (hgap : minimum ≤ gap)
    (hsep : ∀ u ∈ levels, ∀ v ∈ levels, u ≠ v → (gap : ℤ) < |u - v|) :
    EndpointBoundaryPadded a b (minimum : ℤ) point := by
  have hp : (0 : ℤ) ≤ padding := Nat.cast_nonneg _
  have hm : (minimum : ℤ) ≤ padding := by exact_mod_cast hmin
  have hg : (minimum : ℤ) ≤ gap := by exact_mod_cast hgap
  have hpoint : lo ≤ point ∧ point ≤ hi := by
    rcases hpad.1 with h | h <;> rcases hpad.2 with h' | h' <;> constructor <;> omega
  constructor
  · by_cases he : a = lo
    · rcases hpad.1 with h | h
      · exact Or.inl (h.trans he.symm)
      · exact Or.inr (by omega)
    · right
      have hs := hsep a ha lo atom.lower_mem he
      rw [abs_of_nonpos (by omega)] at hs
      omega
  · by_cases he : b = hi
    · rcases hpad.2 with h | h
      · exact Or.inl (h.trans he.symm)
      · exact Or.inr (by omega)
    · right
      have hs := hsep b hb hi atom.upper_mem he
      rw [abs_of_nonneg (by omega)] at hs
      omega

namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance componentSlot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}

theorem commonSlot_full_stratum_interval
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hB : ∀ j, B.lower j < B.upper j) (i : Fin 4) (hD : 0 < (C.placement.move i).distance)
    (E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis) :
    E.val.lower (C.placement.move i).axis ≤ C.stratum.box.lower (C.placement.move i).axis ∧
      C.stratum.box.upper (C.placement.move i).axis ≤ E.val.upper (C.placement.move i).axis := by
  let move := C.placement.move i
  have hw : move.hull.lower move.axis < move.hull.upper move.axis := by
    have he := C.placement.move_base_width i move.axis
    have hp := hB move.axis
    have hd : (0 : ℤ) ≤ move.distance := Nat.cast_nonneg _
    simp only [SignedCompactMove.hull, compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_self]
    change move.base.upper move.axis - move.base.lower move.axis = _ at he
    omega
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp E.property
  have hzW := ((mem_literalSliceBox move.hull move.axis (move.hull.lower move.axis)
    ⟨le_rfl, hw⟩ z).mp ((mem_runGeometryCells _ _).mp hz)).1
  have hzS : z ∈ C.stratum.box.cells := by
    intro j
    have hn := C.placement.sweep i j
    exact ⟨hn.1.trans (hzW j).1, (hzW j).2.trans_le hn.2.2⟩
  exact C.stratum.full_normal_owner_interval _ (C.move_axis_free i hD)
    (Finset.mem_image.mpr ⟨z, (mem_runGeometryCells _ _).mpr hzS, he⟩)

theorem commonSlot_endpoint_padding
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hB : ∀ j, B.lower j < B.upper j) (i : Fin 4) (hD : 0 < (C.placement.move i).distance)
    (endpoint : Bool) (E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis)
    (minimum : ℕ) (hnear : 6 ≤ nearFactor) (hmin : minimum ≤ padding) (hgap : minimum ≤ gap) :
    EndpointBoundaryPadded (E.val.lower (C.placement.move i).axis) (E.val.upper (C.placement.move i).axis)
      (minimum : ℤ) (((C.placement.move i).endpointRun endpoint).lower (C.placement.move i).axis) ∧
    EndpointBoundaryPadded (E.val.lower (C.placement.move i).axis) (E.val.upper (C.placement.move i).axis)
      (minimum : ℤ) (((C.placement.move i).endpointRun endpoint).upper (C.placement.move i).axis) := by
  let run := (C.placement.move i).axis
  have hfree := C.move_axis_free i hD
  have atom := C.stratum.free_atom run hfree
  have hchart := C.move_commonSlot_mem_chart i hB E
  have hl : E.val.lower run ∈ actualEndpointLevels F x 3 B.lower run :=
    (mem_actualEndpointLevels F x 3 B.lower run _).mpr ⟨_, hchart, Or.inl rfl⟩
  have hu : E.val.upper run ∈ actualEndpointLevels F x 3 B.lower run :=
    (mem_actualEndpointLevels F x 3 B.lower run _).mpr ⟨_, hchart, Or.inr rfl⟩
  have hcover := C.commonSlot_full_stratum_interval hB i hD E
  have hpad := C.placement.correction_padded i endpoint run
  have hsep : ∀ u ∈ actualEndpointLevels F x 3 B.lower run, ∀ v ∈ actualEndpointLevels F x 3 B.lower run,
      u ≠ v → (gap : ℤ) < |u - v| :=
    fun _ hu _ hv hn => actualEndpointLevels_separated F x 3 B.lower hnear run hu hv hn
  exact ⟨atom.padded_point_in_owner _ _ _ minimum padding gap hl hu hcover hpad.1 hmin hgap hsep,
    atom.padded_point_in_owner _ _ _ minimum padding gap hl hu hcover hpad.2 hmin hgap hsep⟩

end ActualPrivateCompactComponent

theorem SignedCompactMove.endpointRun_width {d : ℕ} (move : SignedCompactMove d) (endpoint : Bool) :
    (move.endpointRun endpoint).upper move.axis - (move.endpointRun endpoint).lower move.axis = (move.distance : ℤ) := by
  simp [SignedCompactMove.endpointRun, compactRelocationRun, HalfOpenLatticeBox.axisSlab]

theorem ActualCompactCorrectionChoice.normal_endpoint_padding
    {nearFactor gap M padding extent pitch clearance componentSlot a K : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (r : ActualCompactCorrectionRequest C) (slot : ℕ)
    (chosen : ActualCompactCorrectionChoice C hM route a K r slot)
    (minimum : ℕ) (hg0 : 0 < minimum) (hpad : minimum ≤ padding) (hgap : minimum ≤ gap)
    (hnear : 6 ≤ nearFactor) (k : Fin chosen.packet.packet.count) (owner : Site 4)
    (hne : ∃ z, z ∈ (chosen.packet.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) :
    let move := C.placement.move r.1
    EndpointBoundaryPadded ((F.boxAt x owner).lower move.axis) ((F.boxAt x owner).upper move.axis)
      (minimum : ℤ) ((move.endpointRun r.2.1).lower move.axis) ∧
    EndpointBoundaryPadded ((F.boxAt x owner).lower move.axis) ((F.boxAt x owner).upper move.axis)
      (minimum : ℤ) ((move.endpointRun r.2.1).upper move.axis) := by
  let move := C.placement.move r.1
  have hB (i : Fin 4) : B.lower i < B.upper i := by
    have hp := C.original_minimum i
    have hg : (0 : ℤ) < minimum := by exact_mod_cast hg0
    have hh : (minimum : ℤ) ≤ padding := by exact_mod_cast hpad
    omega
  obtain ⟨d, hd, _⟩ := nearbyAssignedBoxes_site_witness F x 3 B.lower (C.move_commonSlot_mem_chart r.1 hB r.2.2.1)
  obtain ⟨e, he, _⟩ := nearbyAssignedBoxes_site_witness F x 3 B.lower (C.move_commonSlot_mem_chart r.1 hB r.2.2.2)
  have hPair : F.boxAt x owner = r.2.2.1.val ∨ F.boxAt x owner = r.2.2.2.val := by
    rcases chosen.fits k with hf | hf
    · exact hf.intersecting_actual_owner ⟨d, hd⟩ ⟨e, he⟩ owner hne
    · exact (hf.intersecting_actual_owner ⟨e, he⟩ ⟨d, hd⟩ owner hne).symm
  have hD : 0 < move.distance := by
    obtain ⟨z, hz, _⟩ := hne
    have hz' : (chosen.packet.packet.box k).lower move.axis ≤ z move.axis ∧
        z move.axis < (chosen.packet.packet.box k).upper move.axis := hz move.axis
    have hl : (chosen.packet.packet.box k).lower move.axis = (move.endpointRun r.2.1).lower move.axis := (chosen.literal k).1
    have hu : (chosen.packet.packet.box k).upper move.axis = (move.endpointRun r.2.1).upper move.axis := (chosen.literal k).2
    have hw := move.endpointRun_width r.2.1
    have hp : (0 : ℤ) < move.distance := by omega
    exact_mod_cast hp
  rcases hPair with ho | ho
  · rw [ho]
    exact C.commonSlot_endpoint_padding hB r.1 hD r.2.1 r.2.2.1 minimum hnear hpad hgap
  · rw [ho]
    exact C.commonSlot_endpoint_padding hB r.1 hD r.2.1 r.2.2.2 minimum hnear hpad hgap

theorem DirectionalHoleKind.sideCondition_mono_bound {movie : Fin 4}
    (kind : DirectionalHoleKind movie) {M B0 B1 : ℕ} (hB : B0 ≤ B1)
    (B : HalfOpenLatticeBox 4) (h : kind.sideCondition M B0 B) : kind.sideCondition M B1 B := by
  have hb : (B0 : ℤ) ≤ B1 := by exact_mod_cast hB
  cases kind with
  | bounded => exact fun i => (h i).trans hb
  | movieLong => exact fun i hi => (h i hi).trans hb
  | baseRun axis haxis => exact ⟨h.1, fun i hi => (h.2 i hi).trans hb⟩

theorem literalRunHoleKind_requiredGap_run (movie run : Fin 4) (g0 G : ℕ) :
    (literalRunHoleKind movie run).requiredGap g0 G run = g0 := by
  by_cases h : run = movie
  · rw [literalRunHoleKind, dif_pos h]
    simp [DirectionalHoleKind.requiredGap, h]
  · rw [literalRunHoleKind, dif_neg h]
    simp [DirectionalHoleKind.requiredGap, h]

theorem ActualCompactCorrectionChoice.directional_fragment
    {nearFactor gap g0 terminal padding extent pitch clearance componentSlot a K slots B0 G : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P (augmentedRoutingPeriod g0 terminal)
      padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (r : ActualCompactCorrectionRequest C) (slot : Fin slots)
    (chosen : ActualCompactCorrectionChoice C hM route a K r slot.val)
    (movie : Fin 4) (owner : Site 4) (k : Fin chosen.packet.packet.count)
    (hne : ∃ z, z ∈ (chosen.packet.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells)
    (hg0 : 0 < g0) (ht : 0 < terminal) (hpad : g0 ≤ padding) (ha : g0 ≤ a)
    (hpadgap : padding ≤ gap) (hB0 : 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0)
    (hfactor : 18 ≤ nearFactor) (hG : g0 ≤ G) (hclear : G ≤ clearance)
    (hcut : a * augmentedRoutingPeriod g0 terminal + G ≤ gap)
    (hbudget : paletteTubeRadius slots pitch clearance + G ≤ gap) :
    DirectionalHoleAdmissible (F.boxAt x owner)
      (literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner))
      movie terminal g0 B0 G (literalRunHoleKind movie (C.placement.move r.1).axis) := by
  obtain ⟨hwidth, hside⟩ := ActualCompactCorrectionChoice.terminal_fragment_widths C hM route r slot chosen
    hg0 ht hpad ha k owner movie hne
  have hg0' : (0 : ℤ) < g0 := by exact_mod_cast hg0
  refine ⟨?_, hwidth, (literalRunHoleKind movie (C.placement.move r.1).axis).sideCondition_mono_bound hB0 _ hside, ?_⟩
  · intro i
    change (F.boxAt x owner).lower i ≤ max _ _ ∧ max _ _ ≤ min _ _ ∧ min _ _ ≤ (F.boxAt x owner).upper i
    have hw : (g0 : ℤ) ≤ min ((chosen.packet.packet.box k).upper i) ((F.boxAt x owner).upper i) -
      max ((chosen.packet.packet.box k).lower i) ((F.boxAt x owner).lower i) := hwidth i
    exact ⟨le_max_right _ _, by omega, min_le_right _ _⟩
  · intro i
    let move := C.placement.move r.1
    by_cases hi : i = move.axis
    · subst i
      have hp := ActualCompactCorrectionChoice.normal_endpoint_padding C hM route r slot.val chosen g0 hg0 hpad
        (hpad.trans hpadgap) (by omega) k owner hne
      change EndpointBoundaryPadded ((F.boxAt x owner).lower move.axis) ((F.boxAt x owner).upper move.axis)
        (g0 : ℤ) ((move.endpointRun r.2.1).lower move.axis) ∧
        EndpointBoundaryPadded ((F.boxAt x owner).lower move.axis) ((F.boxAt x owner).upper move.axis)
        (g0 : ℤ) ((move.endpointRun r.2.1).upper move.axis) at hp
      have hl : (chosen.packet.packet.box k).lower move.axis = (move.endpointRun r.2.1).lower move.axis := (chosen.literal k).1
      have hu : (chosen.packet.packet.box k).upper move.axis = (move.endpointRun r.2.1).upper move.axis := (chosen.literal k).2
      have hlo : (F.boxAt x owner).lower move.axis ≤ (chosen.packet.packet.box k).lower move.axis := by
        rcases hp.1.1 with h | h <;> omega
      have hup : (chosen.packet.packet.box k).upper move.axis ≤ (F.boxAt x owner).upper move.axis := by
        rcases hp.2.2 with h | h <;> omega
      change (max _ _ = _ ∨ _ ≤ max _ _ - _) ∧ (min _ _ = _ ∨ _ ≤ _ - min _ _)
      rw [max_eq_left hlo, min_eq_left hup]
      rw [literalRunHoleKind_requiredGap_run]
      constructor
      · rcases hp.1.1 with h | h
        · exact Or.inl (hl.trans h)
        · exact Or.inr (by omega)
      · rcases hp.2.2 with h | h
        · exact Or.inl (hu.trans h)
        · exact Or.inr (by omega)
    · have hcross : ∀ (l : Fin chosen.packet.packet.count) j,
          (CoreRodPaletteKind.rod chosen.face move.axis).IsCutAxis j →
          (chosen.packet.packet.box l).lower j ≤ chosen.packet.center j ∧
            chosen.packet.center j ≤ (chosen.packet.packet.box l).upper j := by
        intro l j hj
        have hj' : j = chosen.face := hj
        subst j
        have hd := chosen.face_depths l
        have hapos : (0 : ℤ) ≤ a := Nat.cast_nonneg _
        constructor <;> omega
      have hgaps := chosen.packet.bounded_axis_fragment_boundary_gaps slot.isLt hfactor hclear hcut hbudget hcross
        k owner hne i hi
      have hreq : ((literalRunHoleKind movie move.axis).requiredGap g0 G i : ℤ) ≤ G := by
        exact_mod_cast (literalRunHoleKind movie move.axis).requiredGap_le_medium hG i
      exact ⟨hgaps.1.imp id (fun h => hreq.trans h), hgaps.2.imp id (fun h => hreq.trans h)⟩

end ContinuousRectangleTilings

end

/-!
# Relative protected positive packets

The complete geometric packet, private index, internal medium separation
and per-carrier directional labels live in relative coordinates. Actual
realization requires only the already-proved endpoint membership condition.
Every box, original tiling and charge region translates literally.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical













namespace RelativeProtectedPacket

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}





theorem atAnchor_region {nearFactor gap A R : ℕ} (T : RelativeProtectedPacket P movie window extent pitch clearance)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ i, anchor i + T.center i ∈ actualEndpointLevels F x A anchor i) :
    (T.atAnchor F x anchor hwindow hreal).region = T.positiveRegion.atAnchor anchor :=
  T.geometry.translate_region anchor

end RelativeProtectedPacket



theorem ActualProtectedPositivePacket.normalizeProtected_region
    {nearFactor gap A R extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (movie : Fin 4) (holeKind : Fin T.packet.count → DirectionalHoleKind movie) (margin : ℕ)
    (hsep : Pairwise fun k l => (T.packet.box k).SeparatedBy (T.packet.box l) (margin : ℤ)) :
    (T.normalizeProtected movie holeKind margin hsep).positiveRegion.atAnchor anchor = T.region := by
  change (T.packet.translate (-anchor)).region.image (fun z => anchor + z) = T.region
  rw [ProtectedPositivePacket.translate_region, siteImage_translate_add, add_neg_cancel]
  simp [ActualProtectedPositivePacket.region]

end ContinuousRectangleTilings

end

/-!
# Coherent selection of complete protected packet families

All packet boxes, private slots, kinds, internal guards and hole labels are
selected together. Matching actual finite charts transports the physical
endpoint tests and the complete owner vector, so validity congruence is proved.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical



namespace RelativeProtectedPacketFamily

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}







theorem center_mem (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    {U : RelativeProtectedPacket P movie window extent pitch clearance} (hU : U ∈ T.packets) :
    U.center ∈ T.centers := Finset.mem_image.mpr ⟨U, hU, rfl⟩

theorem atAnchor_region (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (p : Site 4) :
    T.positiveRegion.atAnchor p = T.packets.biUnion (fun U => U.positiveRegion.atAnchor p) := by
  change (T.packets.biUnion (fun U => U.positiveRegion.region)).image (fun z => p + z) = _
  rw [Finset.biUnion_image]
  rfl

end RelativeProtectedPacketFamily



end ContinuousRectangleTilings

end

/-!
# Normalize genuinely constructed actual positive packet families

The complete physical family is normalized at once. Its actual endpoint
witnesses, full charge vector, carrier count and literal directional
owner fragments become certificates for finite-chart selection.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap A R extent pitch clearance margin : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {p : Site 4} {ι : Type*} [Fintype ι] {slot : ι → ℕ} {kind : ι → CoreRodPaletteKind}
    (packet : ∀ r, ActualProtectedPositivePacket F x P A R extent pitch clearance p (slot r) (kind r))
    (movie : Fin 4) (holeKind : ∀ r, Fin (packet r).packet.count → DirectionalHoleKind movie)
    (hinternal : ∀ r, Pairwise fun k l => ((packet r).packet.box k).SeparatedBy ((packet r).packet.box l) (margin : ℤ))







variable (hdisjoint : Pairwise fun r s => Disjoint (packet r).region (packet s).region)

theorem normalizeActualProtectedFamily_atAnchor :
    (normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).positiveRegion.atAnchor p =
      Finset.univ.biUnion (fun r : ι => (packet r).region) := by
  rw [RelativeProtectedPacketFamily.atAnchor_region]
  ext z
  simp only [normalizeActualProtectedFamily, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨U, ⟨r, rfl⟩, hz⟩
    exact ⟨r, by simpa only [normalizedActualPacket, ActualProtectedPositivePacket.normalizeProtected_region] using hz⟩
  · rintro ⟨r, hz⟩
    refine ⟨normalizedActualPacket packet movie holeKind hinternal r, ⟨r, rfl⟩, ?_⟩
    simpa only [normalizedActualPacket, ActualProtectedPositivePacket.normalizeProtected_region] using hz

theorem normalizeActualProtectedFamily_centers :
    ∀ center ∈ (normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).centers, ∀ i,
      p i + center i ∈ actualEndpointLevels F x A p i := by
  intro center hc i
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hU
  change p i + (-p + (packet r).center) i ∈ actualEndpointLevels F x A p i
  simpa only [Pi.add_apply, Pi.neg_apply, add_neg_cancel_left] using (packet r).levels i

theorem normalizeActualProtectedFamily_count (hslot : Function.Injective slot) :
    (normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).carrierCount =
      ∑ r : ι, (packet r).packet.count := by
  have hi : Function.Injective (normalizedActualPacket packet movie holeKind hinternal) := by
    intro r s he
    exact hslot (congrArg RelativeProtectedPacket.slot he)
  unfold RelativeProtectedPacketFamily.carrierCount normalizeActualProtectedFamily
  rw [Finset.sum_image (fun r _ s _ he => hi he)]
  rfl

theorem normalizeActualProtectedFamily_vector (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P
      ((normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).positiveRegion.atAnchor p) H =
        ∑ r : ι, actualCarrierVector F x P (packet r).region H := by
  rw [normalizeActualProtectedFamily_atAnchor]
  exact actualCarrierVector_biUnion F x P Finset.univ _ (fun _ _ _ _ hne => hdisjoint hne) H

theorem normalizeActualProtectedFamily_directional {M g0 B0 G : ℕ}
    (hadmissible : ∀ r k owner,
      (∃ z, z ∈ ((packet r).packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) →
      DirectionalHoleAdmissible (F.boxAt x owner)
        (literalBoxIntersection ((packet r).packet.box k) (F.boxAt x owner)) movie M g0 B0 G (holeKind r k)) :
    (normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).PhysicalDirectional F x p M g0 B0 G := by
  intro U hU k owner hne
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hU
  have hbox : ((normalizedActualPacket packet movie holeKind hinternal r).geometry.box k).translate p =
      (packet r).packet.box k := by
    change (((packet r).packet.box k).translate (-p)).translate p = _
    rw [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero]
  change DirectionalHoleAdmissible (F.boxAt x owner)
    (literalBoxIntersection (((normalizedActualPacket packet movie holeKind hinternal r).geometry.box k).translate p)
      (F.boxAt x owner)) movie M g0 B0 G (holeKind r k)
  rw [hbox] at hne ⊢
  exact hadmissible r k owner hne

end

end ContinuousRectangleTilings

end

/-!
# Actual compact core and correction packet arrays

The genuine relocated compact core and its genuinely chosen correction
packets are assembled as a single complete relative family at the core
owner. Actual levels and private indices derive disjointness. Its entire
owner vector is the original component's vector, with the fixed carrier
bound and literal directional hole types retained.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ActualPrivateCompactComponent.exists_normalized_core_correction_family
    {nearFactor gap terminal g0 padding extent pitch clearance componentSlot a K slots G B0 : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P (augmentedRoutingPeriod g0 terminal)
      padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal)
    (hB : ∀ j, B.lower j < B.upper j)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (slot : ActualCompactCorrectionRequest C → Fin slots)
    (chosen : ∀ r, ActualCompactCorrectionChoice C hM route a K r (slot r).val)
    (hchosen : ∀ r, (chosen r).internal_margin = G)
    (movie : Fin 4) (p : Site 4) (hnear : CoordinateDistLE (5 * F.scale) B.lower p)
    (hcuts : (actualCoreCuts F x B).card ≤ 3)
    (hcoreSlot : componentSlot < slots) (hslot : Function.Injective slot)
    (hcore : ∀ r, componentSlot ≠ (slot r).val)
    (hfactor : 38 ≤ nearFactor)
    (hclear : max extent (a * augmentedRoutingPeriod g0 terminal) ≤ clearance)
    (hbudget : max extent (a * augmentedRoutingPeriod g0 terminal) + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hg0 : 0 < g0) (ht : 0 < terminal) (hpad : g0 ≤ padding) (ha : g0 ≤ a)
    (hpadgap : padding ≤ gap) (hB0core : extent ≤ B0)
    (hB0run : 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0)
    (hG : g0 ≤ G) (hGclear : G ≤ clearance)
    (hcut : max extent (a * augmentedRoutingPeriod g0 terminal) + G ≤ gap)
    (hgap : paletteTubeRadius slots pitch clearance + G ≤ gap) :
    ∃ T : RelativeProtectedPacketFamily P movie (11 * F.scale)
        (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance,
      T.carrierCount ≤ 1 + (8 * (actualCoarseChartBound 4 3)^2) * K ∧
      (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
      (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < slots ∧ U.internal_margin = G ∧
        (U.slot = componentSlot ∨ ∃ r, U.slot = (slot r).val)) ∧
      (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
      T.PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
        actualCarrierVector F x P (runGeometryCells B) H := by
  let I := Unit ⊕ ActualCompactCorrectionRequest C
  let index : I → ℕ := Sum.elim (fun _ => componentSlot) (fun r => (slot r).val)
  let kind : I → CoreRodPaletteKind := Sum.elim (fun _ => .core (actualCoreCuts F x B))
    (fun r => .rod (chosen r).face (C.placement.move r.1).axis)
  let localPacket (r : I) : ActualProtectedPositivePacket F x P 3 6
      (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance B.lower (index r) (kind r) :=
    Sum.rec (motive := fun r : I => ActualProtectedPositivePacket F x P 3 6
      (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance B.lower (index r) (kind r))
      (fun _ => (C.packet.enlarge_neighborhood (A' := 3) (R' := 6) le_rfl (by decide)).enlarge_extent (le_max_left _ _))
      (fun r => (chosen r).packet.enlarge_extent (le_max_right _ _)) r
  let packet (r : I) : ActualProtectedPositivePacket F x P 8 11
      (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance p (index r) (kind r) :=
    (localPacket r).reanchor p hnear
  have hproper (r : I) : (kind r).IsProper := by
    cases r
    · exact hcuts
    · trivial
  have hindex (r : I) : index r < slots := by
    cases r with
    | inl _ => exact hcoreSlot
    | inr r => exact (slot r).isLt
  have hinj : Function.Injective index := by
    intro r s he
    cases r with
    | inl u =>
      cases s with
      | inl v => exact congrArg Sum.inl (Subsingleton.elim u v)
      | inr s => exact False.elim (hcore s he)
    | inr r =>
      cases s with
      | inl _ => exact False.elim (hcore r he.symm)
      | inr s => exact congrArg Sum.inr (hslot (Fin.ext he))
  have hd : Pairwise fun r s => Disjoint (packet r).region (packet s).region := by
    intro r s hne
    exact (packet r).disjoint_region (packet s) (hproper s) (hindex r) (hindex s)
      (fun _ he => hne (hinj he)) hfactor hclear hbudget
  let holeKind (r : I) : Fin (packet r).packet.count → DirectionalHoleKind movie :=
    Sum.rec (motive := fun r : I => Fin (packet r).packet.count → DirectionalHoleKind movie)
      (fun _ _ => .bounded) (fun r _ => literalRunHoleKind movie (C.placement.move r.1).axis) r
  have hinternal (r : I) : Pairwise fun k l =>
      ((packet r).packet.box k).SeparatedBy ((packet r).packet.box l) (G : ℤ) := by
    exact Sum.rec (motive := fun r : I => Pairwise fun k l =>
      ((packet r).packet.box k).SeparatedBy ((packet r).packet.box l) (G : ℤ))
      (fun _ k l hne => by
        have hk : k.val < 1 := k.isLt
        have hl : l.val < 1 := l.isLt
        exact False.elim (hne (Fin.ext (by omega))))
      (fun r k l hne => by
        change ((chosen r).packet.packet.box k).SeparatedBy ((chosen r).packet.packet.box l) (G : ℤ)
        rw [← hchosen r]
        exact (chosen r).internal_separated hne) r
  let T := normalizeActualProtectedFamily packet movie holeKind hinternal hd
  refine ⟨T, ?_, normalizeActualProtectedFamily_centers packet movie holeKind hinternal hd, ?_, ?_, ?_, ?_⟩
  · rw [normalizeActualProtectedFamily_count packet movie holeKind hinternal hd hinj]
    rw [Fintype.sum_sum_type]
    change (∑ _u : Unit, C.packet.packet.count) +
      (∑ r : ActualCompactCorrectionRequest C, (chosen r).packet.packet.count) ≤ _
    simpa only [Fintype.sum_unique] using C.positive_family_carrier_count_le hM hB route slot chosen
  · intro U hU
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hU
    refine ⟨hproper r, hindex r, rfl, ?_⟩
    cases r with
    | inl _ => exact Or.inl rfl
    | inr r => exact Or.inr ⟨r, rfl⟩
  · intro U hU V hV he
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hV
    exact congrArg (normalizedActualPacket packet movie holeKind hinternal) (hinj he)
  · apply normalizeActualProtectedFamily_directional packet movie holeKind hinternal hd
    intro r
    exact Sum.rec (motive := fun r : I => ∀ k owner,
      (∃ z, z ∈ ((packet r).packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) →
      DirectionalHoleAdmissible (F.boxAt x owner)
        (literalBoxIntersection ((packet r).packet.box k) (F.boxAt x owner)) movie terminal g0 B0 G (holeKind r k))
      (fun _ _ owner hne => C.directional_bounded_fragment movie terminal owner hne hg0 hpad hpadgap hB0core
        hcoreSlot (by omega) hG hGclear (by omega) hgap)
      (fun r k owner hne => ActualCompactCorrectionChoice.directional_fragment C hM route r (slot r) (chosen r)
        movie owner k hne hg0 ht hpad ha hpadgap hB0run (by omega) hG hGclear (by omega) hgap) r
  · intro H
    rw [normalizeActualProtectedFamily_vector packet movie holeKind hinternal hd]
    rw [Fintype.sum_sum_type]
    change (∑ _u : Unit, actualCarrierVector F x P C.packet.region H) +
      (∑ r : ActualCompactCorrectionRequest C, actualCarrierVector F x P (chosen r).packet.region H) = _
    simpa only [Fintype.sum_unique] using C.correctionChoices_exact_owner_vector hM hB route slot chosen H

/-- The correction route and every positive packet are constructed by the
two-axis theorem. Their uniform count is chosen before the physical guard,
regulated scale and source position. -/
theorem TwoAxisCondition.exists_normalized_compact_component_family
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (terminal g0 a : ℕ)
    (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ K : ℕ, ∀ {nearFactor gap padding extent pitch clearance componentSlot slots G B0 : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (B : HalfOpenLatticeBox 4)
      (C : ActualPrivateCompactComponent F x P (augmentedRoutingPeriod g0 terminal)
        padding extent pitch clearance B componentSlot)
      (R : ↥P) (slot : ActualCompactCorrectionRequest C → Fin slots) (movie : Fin 4) (p : Site 4),
      (∀ j, B.lower j < B.upper j) → (∀ j, (R.val j : ℤ) ∣ B.upper j - B.lower j) →
      CoordinateDistLE (5 * F.scale) B.lower p → (actualCoreCuts F x B).card ≤ 3 →
      componentSlot < slots → Function.Injective slot → (∀ r, componentSlot ≠ (slot r).val) →
      38 ≤ nearFactor → max extent (a * augmentedRoutingPeriod g0 terminal) ≤ clearance →
      max extent (a * augmentedRoutingPeriod g0 terminal) + 2 * paletteTubeRadius slots pitch clearance ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch →
      g0 ≤ padding → padding ≤ gap → extent ≤ B0 → 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0 →
      g0 ≤ G → G ≤ clearance → max extent (a * augmentedRoutingPeriod g0 terminal) + G ≤ gap →
      paletteTubeRadius slots pitch clearance + G ≤ gap →
      ∃ T : RelativeProtectedPacketFamily P movie (11 * F.scale)
          (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance,
        T.carrierCount ≤ 1 + (8 * (actualCoarseChartBound 4 3)^2) * K ∧
        (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < slots ∧ U.internal_margin = G ∧
          (U.slot = componentSlot ∨ ∃ r, U.slot = (slot r).val)) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
          actualCarrierVector F x P (runGeometryCells B) H := by
  have hMpos : 0 < augmentedRoutingPeriod g0 terminal := Nat.mul_pos hg0 ht
  obtain ⟨K, gen⟩ := exists_actual_compact_positive_correction_family hP
    (augmentedRoutingPeriod g0 terminal) a hMpos (lt_of_lt_of_le hg0 ha) haM hM
  refine ⟨K, ?_⟩
  intro nf gap padding extent pitch clearance componentSlot slots G B0 F x B C R slot movie p
    hB hgrid hnear hcuts hcoreSlot hslot hcore hfactor hclear hbudget hpitch hpad hpadgap hB0core hB0run hG hGclear hcut hgap
  have hroom : 2 * clearance + slots * pitch ≤ gap := by
    have hb := hbudget
    dsimp only [paletteTubeRadius] at hb
    omega
  obtain ⟨route, chosen, hchosen, _⟩ := gen F x B C R slot hB hgrid (by omega) (by omega) hroom hpitch
  exact C.exists_normalized_core_correction_family hM hB route slot chosen hchosen movie p hnear hcuts
    hcoreSlot hslot hcore hfactor hclear hbudget hg0 ht hpad ha hpadgap hB0core hB0run hG hGclear hcut hgap

end ContinuousRectangleTilings

end

/-!
# Merge actual private compact component families

Distinct component request slots and actual endpoint separation prove all
cross-family disjointness at the common owner anchor. The resulting family
retains the exact sum of the component owner vectors and carrier counts.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem disjoint_site_translate_image {d : ℕ} {U V : Finset (Site d)} (hd : Disjoint U V) (p : Site d) :
    Disjoint (U.image (fun z => p + z)) (V.image (fun z => p + z)) := by
  apply Finset.disjoint_left.mpr
  intro z hzU hzV
  obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hzU
  obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp hzV
  have huv : u = v := add_left_cancel (heu.trans hev.symm)
  exact Finset.disjoint_left.mp hd hu (huv.symm ▸ hv)

theorem RelativeProtectedPacket.disjoint_relative_region_of_actual_slots
    {nearFactor gap A R window extent slots pitch clearance : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
    (U V : RelativeProtectedPacket P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hU : ∀ i, p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hV : ∀ i, p i + V.center i ∈ actualEndpointLevels F x A p i)
    (hproper : V.kind.IsProper) (hsU : U.slot < slots) (hsV : V.slot < slots) (hslots : U.slot ≠ V.slot)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap) :
    Disjoint U.positiveRegion.region V.positiveRegion.region := by
  have hd := (U.atAnchor F x p hwindow hU).disjoint_region (V.atAnchor F x p hwindow hV)
    hproper hsU hsV (fun _ => hslots) hfactor hclear hbudget
  rw [U.atAnchor_region, V.atAnchor_region] at hd
  apply Finset.disjoint_left.mpr
  intro z hzU hzV
  exact Finset.disjoint_left.mp hd (Finset.mem_image.mpr ⟨z, hzU, rfl⟩)
    (Finset.mem_image.mpr ⟨z, hzV, rfl⟩)

namespace RelativeProtectedPacketFamily

section

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}
    {ι : Type*} (S : Finset ι)
    (family : ι → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hcross : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ U ∈ (family j).packets, ∀ V ∈ (family k).packets,
      Disjoint U.positiveRegion.region V.positiveRegion.region)



theorem merge_region :
    (merge S family hcross).positiveRegion.region = S.biUnion (fun j => (family j).positiveRegion.region) := by
  ext z
  change z ∈ (S.biUnion (fun j => (family j).packets)).biUnion (fun U => U.positiveRegion.region) ↔
    z ∈ S.biUnion (fun j => (family j).packets.biUnion (fun U => U.positiveRegion.region))
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨U, ⟨j, hj, hU⟩, hz⟩
    exact ⟨j, hj, U, hU, hz⟩
  · rintro ⟨j, hj, U, hU, hz⟩
    exact ⟨U, ⟨j, hj, hU⟩, hz⟩

theorem merge_atAnchor (p : Site 4) :
    (merge S family hcross).positiveRegion.atAnchor p = S.biUnion (fun j => (family j).positiveRegion.atAnchor p) := by
  change ((merge S family hcross).positiveRegion.region).image (fun z => p + z) = _
  rw [merge_region, Finset.biUnion_image]
  rfl

theorem merge_carrierCount
    (hsets : (↑S : Set ι).PairwiseDisjoint (fun j => (family j).packets)) :
    (merge S family hcross).carrierCount = ∑ j ∈ S, (family j).carrierCount := by
  unfold carrierCount merge
  rw [Finset.sum_biUnion hsets]

theorem merge_vector {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (p : Site 4) (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P ((merge S family hcross).positiveRegion.atAnchor p) H =
      ∑ j ∈ S, actualCarrierVector F x P ((family j).positiveRegion.atAnchor p) H := by
  rw [merge_atAnchor]
  apply actualCarrierVector_biUnion F x P S
  intro j hj k hk hne
  apply disjoint_site_translate_image
  apply Finset.disjoint_left.mpr
  intro z hzJ hzK
  obtain ⟨U, hU, hzU⟩ := Finset.mem_biUnion.mp hzJ
  obtain ⟨V, hV, hzV⟩ := Finset.mem_biUnion.mp hzK
  exact Finset.disjoint_left.mp (hcross j hj k hk hne U hU V hV) hzU hzV

theorem merge_physicalDirectional {nearFactor gap M g0 B0 G : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
    (hd : ∀ j ∈ S, (family j).PhysicalDirectional F x p M g0 B0 G) :
    (merge S family hcross).PhysicalDirectional F x p M g0 B0 G := by
  intro U hU k owner hne
  obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
  exact hd j hj U hU k owner hne

end

end RelativeProtectedPacketFamily

theorem exists_actual_merged_protected_family
    {nearFactor gap A R window extent slots pitch clearance M g0 B0 G count perComponent : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4} {ι : Type*}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
    (S : Finset ι) (family : ι → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ j ∈ S, ∀ center ∈ (family j).centers, ∀ i,
      p i + center i ∈ actualEndpointLevels F x A p i)
    (hmeta : ∀ j ∈ S, ∀ U ∈ (family j).packets, U.kind.IsProper ∧ U.slot < slots ∧ U.internal_margin = G)
    (hslotCross : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ U ∈ (family j).packets, ∀ V ∈ (family k).packets,
      U.slot ≠ V.slot)
    (hslotLocal : ∀ j ∈ S, ∀ U ∈ (family j).packets, ∀ V ∈ (family j).packets, U.slot = V.slot → U = V)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hcount : S.card ≤ count) (hsize : ∀ j ∈ S, (family j).carrierCount ≤ perComponent)
    (hdirectional : ∀ j ∈ S, (family j).PhysicalDirectional F x p M g0 B0 G) :
    ∃ T : RelativeProtectedPacketFamily P movie window extent pitch clearance,
      T.carrierCount ≤ count * perComponent ∧
      (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x A p i) ∧
      (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < slots ∧ U.internal_margin = G) ∧
      (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
      (∀ U ∈ T.packets, ∃ j ∈ S, U ∈ (family j).packets) ∧
      T.PhysicalDirectional F x p M g0 B0 G ∧
      ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
        ∑ j ∈ S, actualCarrierVector F x P ((family j).positiveRegion.atAnchor p) H := by
  have hcross : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ U ∈ (family j).packets, ∀ V ∈ (family k).packets,
      Disjoint U.positiveRegion.region V.positiveRegion.region := by
    intro j hj k hk hne U hU V hV
    exact U.disjoint_relative_region_of_actual_slots F x p V hwindow
      (hreal j hj U.center ((family j).center_mem hU))
      (hreal k hk V.center ((family k).center_mem hV))
      (hmeta k hk V hV).1 (hmeta j hj U hU).2.1 (hmeta k hk V hV).2.1
      (hslotCross j hj k hk hne U hU V hV) hfactor hclear hbudget
  have hsets : (↑S : Set ι).PairwiseDisjoint (fun j => (family j).packets) := by
    intro j hj k hk hne
    exact Finset.disjoint_left.mpr (fun U hU hV => hslotCross j hj k hk hne U hU U hV rfl)
  let T := RelativeProtectedPacketFamily.merge S family hcross
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [RelativeProtectedPacketFamily.merge_carrierCount S family hcross hsets]
    calc
      _ ≤ ∑ _j ∈ S, perComponent := Finset.sum_le_sum hsize
      _ = S.card * perComponent := by simp
      _ ≤ _ := Nat.mul_le_mul_right perComponent hcount
  · intro center hc i
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
    exact hreal j hj U.center ((family j).center_mem hU) i
  · intro U hU
    obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
    exact hmeta j hj U hU
  · intro U hU V hV he
    obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨k, hk, hV⟩ := Finset.mem_biUnion.mp hV
    by_cases hjk : j = k
    · subst k
      exact hslotLocal j hj U hU V hV he
    · exact False.elim (hslotCross j hj k hk hjk U hU V hV he)
  · intro U hU
    exact Finset.mem_biUnion.mp hU
  · exact RelativeProtectedPacketFamily.merge_physicalDirectional S family hcross F x p hdirectional
  · exact RelativeProtectedPacketFamily.merge_vector S family hcross F x p

end ContinuousRectangleTilings

end

/-!
# Actual combined compact-component and correction request labels

One genuine compact class code and bounded component indices label every
relocated core and every literal directed correction. The injection is
proved from actual common-owner indices, and is disjoint from the original
run decoration. These are the labels used by the existing joint coloring.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

section

variable {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (C : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i)





theorem actualCompactFamilyPacketDecoration_injective :
    Function.Injective (actualCompactFamilyPacketDecoration S B slot C bound hcard hpos) := by
  intro r s he
  cases r with
  | inl j =>
    cases s with
    | inl k => exact congrArg Sum.inl (finiteSupportIndex_injective S bound hcard (Sum.inl.inj he))
    | inr s => cases he
  | inr r =>
    cases s with
    | inl k => cases he
    | inr s =>
      exact congrArg Sum.inr
        (actualCompactFamilyCorrectionDecoration_injective S B slot C bound hcard hpos he)



theorem actualCompactFamilyPacketRequestCode_injective (code : ℕ) :
    Function.Injective (actualCompactFamilyPacketRequestCode S B slot C bound hcard hpos code) := by
  intro r s he
  apply actualCompactFamilyPacketDecoration_injective S B slot C bound hcard hpos
  have hd : (code, actualCompactFamilyPacketDecoration S B slot C bound hcard hpos r) =
      (code, actualCompactFamilyPacketDecoration S B slot C bound hcard hpos s) :=
    decoratedPaletteCode_injective he
  exact congrArg Prod.snd hd







end

end ContinuousRectangleTilings

end

/-!
# Construct private slots from the actual joint request colors

The middle third-slot convention leaves the required guards. Actual core
and correction labels have proved membership and injectivity, so their
private slots are constructed in `Fin (3*colors)` without an independent
index-injection premise. Slot provenance recovers packet request labels.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem privateSlotForRequest_injective (requests : Finset ℕ) (color : ℕ → ℕ) (colors : ℕ)
    (hbound : ∀ k ∈ requests, color k < colors)
    (hcolor : Set.InjOn color (requests : Set ℕ)) :
    Function.Injective (privateSlotForRequest requests color colors hbound) := by
  intro k l he
  apply Subtype.ext
  apply hcolor k.property l.property
  have hv := congrArg Fin.val he
  change 3 * color k.val + 1 = 3 * color l.val + 1 at hv
  omega

section

variable {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (C : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i)
    {R : Box 4} {reach margin : ℕ} (p : Site 4) {code : ℕ}
    (hcode : code ∈ actualRunCandidateCodes F R reach margin x p)
    (color : ℕ → ℕ) (colors : ℕ)
    (hbound : ∀ k ∈ jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p,
      color k < colors)



theorem actualCompactFamilyPacketPrivateSlot_injective
    (hcolor : Set.InjOn color
      (jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p : Set ℕ)) :
    Function.Injective (actualCompactFamilyPacketPrivateSlot S B slot C bound hcard hpos p hcode color colors hbound) := by
  intro r s he
  apply actualCompactFamilyPacketRequestCode_injective S B slot C bound hcard hpos code
  have hr := privateSlotForRequest_injective _ color colors hbound hcolor he
  exact congrArg Subtype.val hr

end



end ContinuousRectangleTilings

end

/-!
# Positive normalized compact arrays from actual joint private colors

Private compact placements, all literal signed correction routes and
their positive packets are constructed here. Their union retains the
complete original array vector and genuine terminal directional holes.
The packet count is fixed before the guard and regulated geometry.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem TwoAxisCondition.exists_normalized_compact_array_family_p2mProof_e8ea7edd9784
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (terminal g0 a : ℕ)
    (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ K : ℕ, ∀ {nearFactor gap extent pitch clearance colors G B0 bound reach margin : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
      (R : Box 4) (code : ℕ) (_hcode : code ∈ actualRunCandidateCodes F R reach margin x p)
      {ι : Type} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (tile : ι → ↥P)
      (_hcard : S.card ≤ bound)
      (color : ℕ → ℕ)
      (_hcolorBound : ∀ k ∈ jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p,
        color k < colors)
      (_hcolorInj : Set.InjOn color
        (jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p : Set ℕ)),
      (∀ j ∈ S, ∀ i, (a : ℤ) ≤ (B j).upper i - (B j).lower i ∧
        (B j).upper i - (B j).lower i ≤ (extent : ℤ)) →
      (∀ j ∈ S, ∀ i, ((tile j).val i : ℤ) ∣ (B j).upper i - (B j).lower i) →
      (∀ j ∈ S, (actualCoreCuts F x (B j)).card ≤ 3) →
      (∀ j ∈ S, CoordinateDistLE (5 * F.scale) (B j).lower p) →
      (∀ j ∈ S, ∀ i level, level ∈ actualEndpointLevels F x 3 (B j).lower i →
        ((B j).lower i = level ∨ (a : ℤ) ≤ |(B j).lower i - level|) ∧
          ((B j).upper i = level ∨ (a : ℤ) ≤ |(B j).upper i - level|)) →
      (∀ j ∈ S, FiniteRegionTiling P (B j).finsetCells) →
      (∀ j ∈ S, ∃ T : ActualAtomicStratum F x (B j) (actualCoreCuts F x (B j)),
        BoxEndpointsPadded (B j) T.box (a : ℤ)) →
      38 ≤ nearFactor → max extent (a * augmentedRoutingPeriod g0 terminal) ≤ clearance →
      max extent (a * augmentedRoutingPeriod g0 terminal) + 2 * paletteTubeRadius (3 * colors) pitch clearance ≤ gap →
      (extent : ℤ) + (augmentedRoutingPeriod g0 terminal : ℤ) + (a : ℤ) ≤ pitch →
      (K : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch →
      a ≤ gap → extent ≤ B0 → 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0 →
      g0 ≤ G → G ≤ clearance → max extent (a * augmentedRoutingPeriod g0 terminal) + G ≤ gap →
      paletteTubeRadius (3 * colors) pitch clearance + G ≤ gap →
      ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale)
          (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance,
        T.carrierCount ≤ bound * (1 + (8 * (actualCoarseChartBound 4 3)^2) * K) ∧
        (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          ∃ decoration : JointPaletteDecoration bound (actualCoarseChartBound 4 3),
            U.slot = 3 * color (decoratedPaletteCode code decoration) + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
          ∑ j ∈ S, actualCarrierVector F x P (B j).finsetCells H := by
  obtain ⟨K, gen⟩ := hP.exists_normalized_compact_component_family terminal g0 a hg0 ht ha haM hM
  refine ⟨K, ?_⟩
  intro nf gap extent pitch clearance colors G B0 bound reach margin F x p R code hcode ι S B tile hcard
    color hcolorBound hcolorInj hwidth hgrid hcuts hnear havoid hTile hstratum hfactor hclear hbudget
    hroom hpitch hagap hB0core hB0run hG hGclear hcut hgap
  let requests := jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p
  let coreCode := fun j : ↥S => decoratedPaletteCode code
    (Sum.inl (finiteSupportIndex S bound hcard j) : JointPaletteDecoration bound (actualCoarseChartBound 4 3))
  have hcoreMem (j : ↥S) : coreCode j ∈ requests :=
    mem_jointPalettePotentialRequests F R reach margin x p hcode _
  let coreSlot := fun j : ↥S => privateSlotForRequest requests color colors hcolorBound ⟨coreCode j, hcoreMem j⟩
  have hMpos : 0 < augmentedRoutingPeriod g0 terminal := Nat.mul_pos hg0 ht
  have hapos : 0 < a := hg0.trans_le ha
  have haclear : a ≤ clearance := by
    have hMb : 1 ≤ augmentedRoutingPeriod g0 terminal := hMpos
    have hh := (le_max_right extent (a * augmentedRoutingPeriod g0 terminal)).trans hclear
    nlinarith
  have hroombudget : 2 * clearance + (3 * colors) * pitch ≤ gap := by
    have hb := hbudget
    unfold paletteTubeRadius at hb
    omega
  obtain ⟨C, _⟩ := exists_actual_private_compact_family F x S B coreSlot (by omega) hMpos
    (fun j hj i => (hwidth j hj i).2) (fun j hj i => (hwidth j hj i).1) havoid hTile hstratum
    hroombudget haclear hroom
  have hpos (j : ι) (hj : j ∈ S) (i : Fin 4) : (B j).lower i < (B j).upper i := by
    have hh := (hwidth j hj i).1
    have haZ : (0 : ℤ) < a := by exact_mod_cast hapos
    omega
  let fullSlot := actualCompactFamilyPacketPrivateSlot S B (fun j => (coreSlot j).val) C bound hcard hpos
    p hcode color colors hcolorBound
  have hfullInj : Function.Injective fullSlot :=
    actualCompactFamilyPacketPrivateSlot_injective S B (fun j => (coreSlot j).val) C bound hcard hpos
      p hcode color colors hcolorBound hcolorInj
  have hfullCore (j : ↥S) : fullSlot (Sum.inl j) = coreSlot j := rfl
  let correctionSlot (j : ↥S) (r : ActualCompactCorrectionRequest (C j)) : Fin (3 * colors) :=
    fullSlot (Sum.inr ⟨j, r⟩)
  have hcorrectionInj (j : ↥S) : Function.Injective (correctionSlot j) := by
    intro r s he
    have hh := hfullInj he
    exact (Sigma.mk.inj_iff.mp (Sum.inr.inj hh)).2.eq
  have hcoreNe (j : ↥S) (r : ActualCompactCorrectionRequest (C j)) :
      (coreSlot j).val ≠ (correctionSlot j r).val := by
    intro he
    have hh : fullSlot (Sum.inl j) = fullSlot (Sum.inr ⟨j, r⟩) := by
      rw [hfullCore]
      exact Fin.ext he
    have bad := hfullInj hh
    cases bad
  have hcomponent (j : ↥S) : ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale)
      (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance,
      T.carrierCount ≤ 1 + (8 * (actualCoarseChartBound 4 3)^2) * K ∧
      (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
      (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
        (U.slot = (coreSlot j).val ∨ ∃ r, U.slot = (correctionSlot j r).val)) ∧
      (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
      T.PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H = actualCarrierVector F x P (runGeometryCells (B j.val)) H :=
    gen F x (B j.val) (C j) (tile j.val) (correctionSlot j) 3 p (hpos j.val j.property) (hgrid j.val j.property)
      (hnear j.val j.property) (hcuts j.val j.property) (coreSlot j).isLt (hcorrectionInj j) (hcoreNe j)
      hfactor hclear hbudget hpitch ha hagap hB0core hB0run hG hGclear hcut hgap
  choose family hcount hreal hmeta hlocalSlot hdirectional hvector using hcomponent
  let component : ActualCompactFamilyPacketIndex S B (fun j => (coreSlot j).val) C → ↥S :=
    Sum.elim id Sigma.fst
  have hprovenance (j : ↥S) (U) (hU : U ∈ (family j).packets) :
      ∃ r : ActualCompactFamilyPacketIndex S B (fun j => (coreSlot j).val) C,
        component r = j ∧ U.slot = (fullSlot r).val := by
    rcases (hmeta j U hU).2.2.2 with h | ⟨r, h⟩
    · exact ⟨Sum.inl j, rfl, by rw [hfullCore]; exact h⟩
    · exact ⟨Sum.inr ⟨j, r⟩, rfl, h⟩
  have hcross (j k : ↥S) (hne : j ≠ k) (U) (hU : U ∈ (family j).packets)
      (V) (hV : V ∈ (family k).packets) : U.slot ≠ V.slot := by
    intro he
    obtain ⟨r, hr, hUr⟩ := hprovenance j U hU
    obtain ⟨s, hs, hVs⟩ := hprovenance k V hV
    have heq : fullSlot r = fullSlot s := Fin.ext (hUr.symm.trans (he.trans hVs))
    exact hne (hr.symm.trans ((congrArg component (hfullInj heq)).trans hs))
  obtain ⟨T, hTcount, hTreal, hTmeta, hTslot, hTsource, hTdirectional, hTvector⟩ :=
    exists_actual_merged_protected_family F x p Finset.univ family le_rfl
      (fun j _ => hreal j) (fun j _ U hU => ⟨(hmeta j U hU).1, (hmeta j U hU).2.1, (hmeta j U hU).2.2.1⟩)
      (fun j _ k _ hne U hU V hV => hcross j k hne U hU V hV)
      (fun j _ => hlocalSlot j) hfactor hclear hbudget
      (by simpa only [Finset.card_univ, Fintype.card_coe] using hcard)
      (fun j _ => hcount j) (fun j _ => hdirectional j)
  refine ⟨T, hTcount, hTreal, ?_, hTslot, hTdirectional, ?_⟩
  · intro U hU
    obtain ⟨j, _, hj⟩ := hTsource U hU
    obtain ⟨r, _, hr⟩ := hprovenance j U hj
    refine ⟨(hTmeta U hU).1, (hTmeta U hU).2.1, (hTmeta U hU).2.2, ?_⟩
    refine ⟨actualCompactFamilyPacketDecoration S B (fun j => (coreSlot j).val) C bound hcard hpos r, ?_⟩
    exact hr
  · intro H
    rw [hTvector]
    simp_rw [hvector, runGeometryCells_eq_finsetCells_palette]
    exact Finset.sum_coe_sort S (fun j => actualCarrierVector F x P (B j).finsetCells H)

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_normalized_compact_array_family_p2mProof_e8ea7edd9784 := @ContinuousRectangleTilings.TwoAxisCondition.exists_normalized_compact_array_family_p2mProof_e8ea7edd9784
