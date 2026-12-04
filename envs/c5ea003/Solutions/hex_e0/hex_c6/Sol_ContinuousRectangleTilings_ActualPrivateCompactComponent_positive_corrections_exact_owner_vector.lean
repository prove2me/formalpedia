-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualPrivateCompactComponent.positive_corrections_exact_owner_vector
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:06:22.294383+00:00
-- url     : https://prove2.me/submissions/aeca628a-5e5f-4f23-9c07-0db1bc182c06

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_48.hex_3d.Def_RectangleTilingsSignedPositiveCorrections
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_8f.hex_2f.Def_RectangleTilingsActualCompactCorrectionGeometry
import Definitions.hex_c0.hex_c7.Def_RectangleTilingsActualOrthantAggregation
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_3f.hex_f5.Def_RectangleTilingsRelocation
import Definitions.hex_ee.hex_c1.Def_RectangleTilingsSignedPalettes
import Definitions.hex_17.hex_59.Def_RectangleTilingsProtectedCorePlacement
import Definitions.hex_9e.hex_f3.Def_RectangleTilingsActualCompactFamilyPlacement
import Definitions.hex_e5.hex_77.Def_RectangleTilingsCompactRelocation
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_1a.hex_4b.Def_RectangleTilingsActualRunPaletteCapacity
import Definitions.hex_3e.hex_9a.Def_RectangleTilingsActualCompactCorrectionRequests
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_6a.hex_3c.Def_RectangleTilingsActualPaletteCapacity
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_d3.hex_fd.Def_RectangleTilingsActualSelectedCorePadding
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Theorems.hex_95.hex_ee.Thm_ContinuousRectangleTilings_literalEndpoint_signed_edge_sum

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









theorem signedCompactPaletteStage_zero {d : ℕ} (B : HalfOpenLatticeBox d) (z : Site d) :
    signedCompactPaletteStage B z 0 = B := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [signedCompactPaletteStage, HalfOpenLatticeBox.translate]

theorem signedCompactPaletteStage_last {d : ℕ} (B : HalfOpenLatticeBox d) (z : Site d) :
    signedCompactPaletteStage B z d = B.translate z := by
  apply HalfOpenLatticeBox.ext <;> funext j <;>
    simp [signedCompactPaletteStage, HalfOpenLatticeBox.translate]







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







end ContinuousRectangleTilings

end

/-!
# Independent endpoint and sign choices for positive relocation corrections

For a leftward move, the same two literal endpoint intervals occur with
opposite transfer signs.  Endpoint geometry and transfer sign are separate
parameters throughout this module.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical













theorem SignedCompactMove.source_eq_target_of_distance_zero {d : ℕ}
    (S : SignedCompactMove d) (hzero : S.distance = 0) : S.source = S.target := by
  have hm : S.base.translate (Pi.single S.axis (S.distance : ℤ)) = S.base := by
    apply HalfOpenLatticeBox.ext <;> funext j <;>
      simp [HalfOpenLatticeBox.translate, hzero]
  cases hf : S.forward <;> simp [SignedCompactMove.source, SignedCompactMove.target, hf, hm]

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















theorem FiniteEndpointAtom.full_interval {levels : Finset ℤ} {lo hi lower upper point : ℤ}
    (h : FiniteEndpointAtom levels lo hi) (hl : lower ∈ levels) (hu : upper ∈ levels)
    (hpoint : lo ≤ point ∧ point < hi) (howner : lower ≤ point ∧ point < upper) :
    lower ≤ lo ∧ hi ≤ upper := by
  have h₁ := h.no_interior lower hl
  have h₂ := h.no_interior upper hu
  constructor <;> omega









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
# Conservation after independently placing actual compact corrections

The requested positive regions may use different private slots. Their
entire actual owner vectors still sum to the same literal signed move
correction. Zero moves and zero routing weights contribute empty regions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem SignedCompactMove.correction_eq_zero_of_distance_zero {d nearFactor gap : ℕ}
    (move : SignedCompactMove d) (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (P : Finset (Box d)) (H : HalfOpenLatticeBox d)
    (hzero : move.distance = 0) (hbase : ∀ j, move.base.lower j ≤ move.base.upper j) :
    move.correction F x P H = 0 := by
  have h := move.exact_owner_vector F x P hbase H
  rw [move.source_eq_target_of_distance_zero hzero] at h
  exact add_left_cancel (show actualCarrierVector F x P (runGeometryCells move.target) H +
    move.correction F x P H = actualCarrierVector F x P (runGeometryCells move.target) H + 0 by simpa using h)

theorem ActualPrivateCompactComponent.positive_corrections_exact_owner_vector_p2mProof_6531034ddc35
    {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M)
    (hB : ∀ j, B.lower j < B.upper j)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (region : ActualCompactCorrectionRequest C → Finset (Site 4))
    (hzeroMove : ∀ i, (C.placement.move i).distance = 0 → ∀ r,
      region ⟨i, r⟩ = ∅)
    (hzeroWeight : ∀ i hD endpoint D E, (route i hD).weight D E = 0 →
      region ⟨i, endpoint, D, E⟩ = ∅)
    (hcharge : ∀ i hD endpoint D E, (route i hD).weight D E ≠ 0 → ∀ H,
      actualCarrierVector F x P (region ⟨i, endpoint, D, E⟩) H = faceOwnerCharge E.val D.val H
        (projectedRunChargeMap P (C.placement.move i).axis M (fun R hR => hM R hR (C.placement.move i).axis)
          (((C.placement.move i).endpointRun endpoint).lower (C.placement.move i).axis)
          (C.placement.move i).distance (C.placement.move_distance_dvd i)
          (signedRunTransfer (relocationEndpointSign (C.placement.move i).forward endpoint)
            ((route i hD).weight D E))))
    (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P C.packet.region H +
      (∑ r : ActualCompactCorrectionRequest C, actualCarrierVector F x P (region r) H) =
        actualCarrierVector F x P (runGeometryCells B) H := by
  have haxis (i : Fin 4) :
      (∑ r : Bool × (CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis ×
          CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis),
        actualCarrierVector F x P (region ⟨i, r⟩) H) = (C.placement.move i).correction F x P H := by
    let move := C.placement.move i
    have hb (j : Fin 4) : move.base.lower j < move.base.upper j := by
      have hw := C.placement.move_base_width i j
      have hp := hB j
      change move.base.upper j - move.base.lower j = _ at hw
      omega
    by_cases hD : 0 < move.distance
    · let T := route i hD
      have hstable := normalOwnerInvariant_of_full_interval F x move.hull move.axis
        (fun E hE => C.move_full_normal_owner_interval i hD hE)
      have heach (endpoint : Bool) :
          (∑ e : CommonIntervalSlot F x move.hull move.axis × CommonIntervalSlot F x move.hull move.axis,
            actualCarrierVector F x P (region ⟨i, endpoint, e⟩) H) =
          signedRunTransfer (relocationEndpointSign move.forward endpoint)
            (actualCarrierVector F x P (runGeometryCells (move.endpointRun endpoint)) H) := by
        trans ∑ e : CommonIntervalSlot F x move.hull move.axis × CommonIntervalSlot F x move.hull move.axis,
          faceOwnerCharge e.2.val e.1.val H
            (projectedRunChargeMap P move.axis M (fun R hR => hM R hR move.axis)
              ((move.endpointRun endpoint).lower move.axis) move.distance (C.placement.move_distance_dvd i)
              (signedRunTransfer (relocationEndpointSign move.forward endpoint) (T.weight e.1 e.2)))
        · apply Finset.sum_congr rfl
          intro e _
          by_cases he : T.weight e.1 e.2 = 0
          · rw [hzeroWeight i hD endpoint e.1 e.2 he]
            simp only [he, signedRunTransfer, neg_zero, ite_self, map_zero, faceOwnerCharge]
            simp [actualCarrierVector, actualCarrierFragment, finiteRegionCharge]
          · exact hcharge i hD endpoint e.1 e.2 he H
        · exact literalEndpoint_signed_edge_sum F x M hM move.base move.axis move.distance hD
            (C.placement.move_distance_dvd i) (fun j => (hb j).le) endpoint
            (relocationEndpointSign move.forward endpoint) hstable T H
      rw [Fintype.sum_prod_type, Fintype.sum_bool, heach true, heach false]
      change _ = move.correction F x P H
      cases hf : move.forward <;>
        simp only [relocationEndpointSign, hf, Bool.false_eq_true, if_false, if_true,
          Bool.not_false, Bool.not_true, signedRunTransfer, SignedCompactMove.correction,
          sub_eq_add_neg, add_comm]
    · have hz : move.distance = 0 := by omega
      have hr (r : Bool × (CommonIntervalSlot F x move.hull move.axis ×
          CommonIntervalSlot F x move.hull move.axis)) : region ⟨i, r⟩ = ∅ := hzeroMove i hz r
      simp_rw [hr]
      rw [move.correction_eq_zero_of_distance_zero F x P H hz (fun j => (hb j).le)]
      simp [actualCarrierVector, actualCarrierFragment, finiteRegionCharge]
  rw [show (∑ r : ActualCompactCorrectionRequest C, actualCarrierVector F x P (region r) H) =
      ∑ i : Fin 4, (C.placement.move i).correction F x P H by
    change (∑ r : (Σ i : Fin 4, Bool ×
        (CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis ×
          CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis)),
        actualCarrierVector F x P (region r) H) = _
    rw [Fintype.sum_sigma]
    exact Finset.sum_congr rfl (fun i _ => haxis i)]
  exact C.exact_owner_vector H

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualPrivateCompactComponent.positive_corrections_exact_owner_vector_p2mProof_6531034ddc35 := @ContinuousRectangleTilings.ActualPrivateCompactComponent.positive_corrections_exact_owner_vector_p2mProof_6531034ddc35
