-- Prove2me | solution 1 for ContinuousRectangleTilings.literalEndpoint_signed_edge_sum
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T04:53:03.00881+00:00
-- url     : https://prove2.me/submissions/c120e954-e050-41d5-818a-451eb0844a9d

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
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_e5.hex_77.Def_RectangleTilingsCompactRelocation
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_48.hex_3d.Def_RectangleTilingsSignedPositiveCorrections
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses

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
# Literal transverse slice routing and common normal intervals

A genuinely variable axis of a refined aligned class is wholly contained
in every coarse slot it meets. Consequently owner labels are constant on
normal lines. This permits one projected face routing to be used through
the complete original normal interval, rather than independently choosing
a routing at each height.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators































/-- Every owner fragment is the extrusion of one fixed projected fragment
through the literal full interval, including its original endpoints. -/
theorem NormalOwnerInvariant.fragment_extruded {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} (h : NormalOwnerInvariant F x B i)
    (L : ℕ) (hLpos : 0 < L) (hside : B.upper i = B.lower i + (L : ℤ))
    (D : HalfOpenLatticeBox 4) :
    actualCarrierFragment F x (runGeometryCells B) D =
      extrudedRegion i (B.lower i) L
        (projectedRegionSlice i (B.lower i) (actualCarrierFragment F x (runGeometryCells B) D)) := by
  classical
  have hbase : B.lower i ≤ B.lower i ∧ B.lower i < B.upper i :=
    ⟨le_rfl, by rw [hside]; exact lt_add_of_pos_right _ (by exact_mod_cast hLpos)⟩
  ext u
  have he : Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (u i) (Fin.removeNth i u) = u :=
    Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
  constructor
  · intro hu
    have huB := (mem_runGeometryCells _ _).mp (Finset.mem_filter.mp hu).1
    have hz := huB i
    have hp : Fin.removeNth i u ∈ projectedRegionSlice i (u i)
        (actualCarrierFragment F x (runGeometryCells B) D) := by
      rw [mem_projectedRegionSlice, he]
      exact hu
    rw [h.slice_fragment_eq hz hbase D] at hp
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    exact ⟨hz.1, by rw [← hside]; exact hz.2, hp⟩
  · intro hu
    obtain ⟨hlo, hhi, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hz : B.lower i ≤ u i ∧ u i < B.upper i := ⟨hlo, by rw [hside]; exact hhi⟩
    rw [h.slice_fragment_eq hbase hz D, mem_projectedRegionSlice, he] at hp
    exact hp

theorem NormalOwnerInvariant.fragment_charge_lift {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} (h : NormalOwnerInvariant F x B i)
    (P : Finset (Box 4)) (L : ℕ) (hLpos : 0 < L)
    (hside : B.upper i = B.lower i + (L : ℤ))
    (hL : ∀ A ∈ P, (A i : ℕ) ∣ L) (D : HalfOpenLatticeBox 4) :
    projectedExtrusionChargeMap P i (B.lower i) L hL
      (finiteRegionCharge (deleteAxisPalette P i)
        (projectedRegionSlice i (B.lower i) (actualCarrierFragment F x (runGeometryCells B) D))) =
      actualCarrierVector F x P (runGeometryCells B) D := by
  unfold actualCarrierVector
  conv_rhs => rw [h.fragment_extruded L hLpos hside D]
  exact projectedExtrusionChargeMap_finiteRegion P i (B.lower i) L hL _

/-- Lifting all weights through one unchanged interval recovers exactly
the entire four-dimensional owner-incidence vector. -/
theorem common_interval_routing_lift_balance {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (P : Finset (Box 4)) (B : HalfOpenLatticeBox 4) (i : Fin 4)
    (hstable : NormalOwnerInvariant F x B i) (L : ℕ) (hLpos : 0 < L)
    (hside : B.upper i = B.lower i + (L : ℤ)) (hL : ∀ A ∈ P, (A i : ℕ) ∣ L)
    {V : Type*} [Fintype V] (owner : V → HalfOpenLatticeBox 4)
    (f : V → V → RectangleChargeRing (deleteAxisPalette P i))
    (hbalance : ∀ D, (∑ E, f E D) - (∑ E, f D E) =
      finiteRegionCharge (deleteAxisPalette P i)
        (projectedRegionSlice i (B.lower i) (actualCarrierFragment F x (runGeometryCells B) (owner D)))) :
    ∀ D, (∑ E, projectedExtrusionChargeMap P i (B.lower i) L hL (f E D)) -
        (∑ E, projectedExtrusionChargeMap P i (B.lower i) L hL (f D E)) =
      actualCarrierVector F x P (runGeometryCells B) (owner D) := by
  intro D
  have h := congrArg (projectedExtrusionChargeMap P i (B.lower i) L hL) (hbalance D)
  rw [map_sub, map_sum, map_sum, hstable.fragment_charge_lift P L hLpos hside hL] at h
  exact h



end ContinuousRectangleTilings

end

/-!
# Coherent compression of the complete actual owner-incidence vector

Each multi-tail piece has two genuinely variable axes. Normal owner
constancy retains both complete M-divisible intervals in each nonempty
actual owner fragment, so that fragment itself has zero charge. Thus the
literal geometric partition compresses the entire vector simultaneously.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators









namespace VariableRunTemplate

variable {d M base h0 : ℕ} {C : AlignedAnchorClass d} (T : VariableRunTemplate C M base h0)











end VariableRunTemplate























/-- The same interval routing recovers the exact four-dimensional fragment
vector after lifting through its unaltered normal interval. -/
theorem CommonIntervalOwnerRouting.lift_balance {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4}
    {V : Type*} [Fintype V] {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hstable : NormalOwnerInvariant F x B i)
    (L : ℕ) (hLpos : 0 < L) (hside : B.upper i = B.lower i + (L : ℤ))
    (hL : ∀ A ∈ P, (A i : ℕ) ∣ L) :
    ∀ D, (∑ E, projectedExtrusionChargeMap P i (B.lower i) L hL (T.weight E D)) -
        (∑ E, projectedExtrusionChargeMap P i (B.lower i) L hL (T.weight D E)) =
      actualCarrierVector F x P (runGeometryCells B) (owner D) := by
  have hbase : B.lower i < B.upper i := by
    rw [hside]; exact lt_add_of_pos_right _ (by exact_mod_cast hLpos)
  exact common_interval_routing_lift_balance F x P B i hstable L hLpos hside hL
    owner T.weight (T.balance (B.lower i) le_rfl hbase)

end ContinuousRectangleTilings

end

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

























theorem sum_edge_transfer_vector {V A : Type*} [Fintype V] [DecidableEq V] [AddCommGroup A]
    (f : V → V → A) (v : V) :
    (∑ e : V × V, ((if v = e.2 then f e.1 e.2 else 0) -
      (if v = e.1 then f e.1 e.2 else 0))) = (∑ u, f u v) - (∑ u, f v u) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_sub_distrib]
  simp





















end ContinuousRectangleTilings

end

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















theorem NormalOwnerInvariant.owner_mem_commonIntervalSlot_of_subset {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} (h : NormalOwnerInvariant F x B i)
    (U : Finset (Site 4)) (hU : U ⊆ runGeometryCells B) {D : HalfOpenLatticeBox 4}
    (hD : D ∈ actualCarrierSlots F x U) :
    D ∈ actualCarrierSlots F x (runGeometryCells (literalSliceBox B i (B.lower i))) := by
  classical
  obtain ⟨u, hu, hDu⟩ := Finset.mem_image.mp hD
  have huB := (mem_runGeometryCells _ _).mp (hU hu)
  have hb : B.lower i ≤ B.lower i ∧ B.lower i < B.upper i :=
    ⟨le_rfl, (huB i).1.trans_lt (huB i).2⟩
  let v := Function.update u i (B.lower i)
  have hv := mem_box_normal_update B huB i (B.lower i) hb
  have hs : v ∈ (literalSliceBox B i (B.lower i)).cells :=
    (mem_literalSliceBox B i (B.lower i) hb v).mpr ⟨hv, Function.update_self ..⟩
  have he := h u huB v hv (fun j hj => (Function.update_of_ne hj _ _).symm)
  exact Finset.mem_image.mpr ⟨v, (mem_runGeometryCells _ _).mpr hs, he.symm.trans hDu⟩

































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

private theorem signedCorrection_nested_cells_subset {d : ℕ} {A B : HalfOpenLatticeBox d}
    (hn : A.IsNestedIn B) : A.cells ⊆ B.cells := by
  intro u hu i
  exact ⟨(hn i).1.trans (hu i).1, (hu i).2.trans_le (hn i).2.2⟩

theorem literalEndpoint_signed_edge_sum_p2mProof_c5fbc91e1709 {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {P : Finset (Box 4)} (M : ℕ) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (B : HalfOpenLatticeBox 4) (i : Fin 4) (D : ℕ) (hD : 0 < D) (hMd : M ∣ D)
    (hB : ∀ j, B.lower j ≤ B.upper j) (endpoint negative : Bool)
    (hstable : NormalOwnerInvariant F x (compactRelocationHull B i D) i)
    (T : CommonIntervalOwnerRouting F x P (compactRelocationHull B i D) i
      (fun E : CommonIntervalSlot F x (compactRelocationHull B i D) i => E.val))
    (H : HalfOpenLatticeBox 4) :
    let run := compactRelocationRun B i D endpoint
    let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) (run.lower i) D hMd
    let V := CommonIntervalSlot F x (compactRelocationHull B i D) i
    (∑ e : V × V, faceOwnerCharge e.2.val e.1.val H (Φ (signedRunTransfer negative (T.weight e.1 e.2)))) =
      signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells run) H) := by
  dsimp only
  let W := compactRelocationHull B i D
  let run := compactRelocationRun B i D endpoint
  let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) (run.lower i) D hMd
  let V := CommonIntervalSlot F x W i
  have hn := compactRelocationRun_nested_hull B i D endpoint hB
  by_cases hH : H ∈ actualCarrierSlots F x (runGeometryCells (literalSliceBox W i (W.lower i)))
  · let v : V := ⟨H, hH⟩
    let f (E G : V) := Φ (signedRunTransfer negative (T.weight E G))
    have hTerm (e : V × V) : faceOwnerCharge e.2.val e.1.val H (f e.1 e.2) =
        (if v = e.2 then f e.1 e.2 else 0) - (if v = e.1 then f e.1 e.2 else 0) := by
      have h1 : H = e.1.val ↔ v = e.1 := ⟨fun he => Subtype.ext he, congrArg Subtype.val⟩
      have h2 : H = e.2.val ↔ v = e.2 := ⟨fun he => Subtype.ext he, congrArg Subtype.val⟩
      unfold faceOwnerCharge
      rw [h1, h2]
      split <;> split <;> abel
    change (∑ e : V × V, faceOwnerCharge e.2.val e.1.val H (f e.1 e.2)) = _
    trans (∑ E, f E v) - (∑ E, f v E)
    · calc
        _ = ∑ e : V × V, ((if v = e.2 then f e.1 e.2 else 0) -
            (if v = e.1 then f e.1 e.2 else 0)) := Finset.sum_congr rfl (fun e _ => hTerm e)
        _ = _ := sum_edge_transfer_vector f v
    let T' := T.compactRelocationRun (hB i) endpoint
    have hEnd : run.upper i = run.lower i + (D : ℤ) := by
      rw [(compactRelocationRun_endpoints B i D endpoint).1,
        (compactRelocationRun_endpoints B i D endpoint).2]
    have hBase := T'.lift_balance (hstable.mono (signedCorrection_nested_cells_subset hn)) D hD hEnd
      (fun A hA => (hM A hA i).trans hMd) v
    change (∑ E, Φ (T.weight E v)) - (∑ E, Φ (T.weight v E)) =
      actualCarrierVector F x P (runGeometryCells run) H at hBase
    cases negative
    · exact hBase
    · change (∑ E, Φ (-T.weight E v)) - (∑ E, Φ (-T.weight v E)) =
        -actualCarrierVector F x P (runGeometryCells run) H
      simp only [map_neg, Finset.sum_neg_distrib, ← hBase]
      abel
  · have hRun : H ∉ actualCarrierSlots F x (runGeometryCells run) := by
      intro he
      apply hH
      apply hstable.owner_mem_commonIntervalSlot_of_subset _ _ he
      intro u hu
      exact (mem_runGeometryCells _ _).mpr (signedCorrection_nested_cells_subset hn ((mem_runGeometryCells _ _).mp hu))
    have hzero := actualCarrierVector_eq_zero_outside F x P (runGeometryCells run) hRun
    rw [hzero]
    have hz (e : V × V) :
        faceOwnerCharge e.2.val e.1.val H (Φ (signedRunTransfer negative (T.weight e.1 e.2))) = 0 := by
      have h1 : H ≠ e.1.val := fun he => hH (he.symm ▸ e.1.property)
      have h2 : H ≠ e.2.val := fun he => hH (he.symm ▸ e.2.property)
      simp [faceOwnerCharge, h1, h2]
    change (∑ e : V × V, faceOwnerCharge e.2.val e.1.val H
      (Φ (signedRunTransfer negative (T.weight e.1 e.2)))) = _
    rw [Finset.sum_eq_zero (fun e _ => hz e)]
    simp [signedRunTransfer]











end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.literalEndpoint_signed_edge_sum_p2mProof_c5fbc91e1709 := @ContinuousRectangleTilings.literalEndpoint_signed_edge_sum_p2mProof_c5fbc91e1709
