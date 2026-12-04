-- Prove2me | Definitions.hex_e5.hex_77.Def_RectangleTilingsCompactRelocation
-- name    : RectangleTilingsCompactRelocation
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:21:58.378181+00:00
-- url     : https://prove2.me/theorems/e57714b6-e198-5d8d-9e89-31c3444a2f3d
-- title:
--   RectangleTilingsCompactRelocation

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
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_3f.hex_f5.Def_RectangleTilingsRelocation
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance

/-!
# Literal endpoint corrections for compact relocation

The hull stays in one actual owner stratum in the moving coordinate.
A common projected routing on this hull restricts to both end corrections.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- The entire physical sweep of a nonnegative displacement. -/
def compactRelocationHull {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (D : ℕ) :
    HalfOpenLatticeBox d :=
  B.axisSlab i (B.lower i) (B.upper i + (D : ℤ))

/-- The lower endpoint run contributes positively and the upper negatively
when the displaced carrier is used in place of the source carrier. -/
def compactRelocationRun {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d) (D : ℕ) (upper : Bool) :
    HalfOpenLatticeBox d :=
  let start := if upper then B.upper i else B.lower i
  B.axisSlab i start (start + (D : ℤ))

















private theorem literalSlice_axisSlab {d : ℕ} (B : HalfOpenLatticeBox d)
    (i : Fin d) (lo hi z : ℤ) :
    literalSliceBox (B.axisSlab i lo hi) i z = literalSliceBox B i z := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases hj : j = i
  all_goals first
    | subst j; simp [literalSliceBox, HalfOpenLatticeBox.axisSlab]
    | simp [literalSliceBox, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]

/-- Restrict a common routing to a shorter literal interval, with the
same family of actual owners and the same projected weight on each edge. -/
def CommonIntervalOwnerRouting.restrict_axisSlab {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4}
    {V : Type*} [Fintype V] {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner)
    (lo hi : ℤ) (hlo : B.lower i ≤ lo) (hhi : hi ≤ B.upper i) :
    CommonIntervalOwnerRouting F x P (B.axisSlab i lo hi) i owner where
  weight := T.weight
  adjacent := by
    intro D E he z hzlo hzhi
    rw [literalSlice_axisSlab]
    simp only [HalfOpenLatticeBox.axisSlab, Function.update_self] at hzlo hzhi
    exact T.adjacent D E he z (hlo.trans hzlo) (hzhi.trans_le hhi)
  transverse := T.transverse
  balance := by
    intro z hzlo hzhi D
    have hSlab := And.intro hzlo hzhi
    simp only [HalfOpenLatticeBox.axisSlab, Function.update_self] at hzlo hzhi
    have hB : B.lower i ≤ z ∧ z < B.upper i := ⟨hlo.trans hzlo, hzhi.trans_le hhi⟩
    have he :
        projectedRegionSlice i z (actualCarrierFragment F x (runGeometryCells (B.axisSlab i lo hi)) (owner D)) =
          projectedRegionSlice i z (actualCarrierFragment F x (runGeometryCells B) (owner D)) := by
      rw [← projected_literalSlice_fragment F x _ i z hSlab,
        ← projected_literalSlice_fragment F x _ i z hB, literalSlice_axisSlab]
    rw [he]
    exact T.balance z hB.1 hB.2 D

private theorem compactRelocationRun_slab_hull {d : ℕ} (B : HalfOpenLatticeBox d) (i : Fin d)
    (D : ℕ) (upper : Bool) :
    compactRelocationRun B i D upper = (compactRelocationHull B i D).axisSlab i
      (if upper then B.upper i else B.lower i) ((if upper then B.upper i else B.lower i) + (D : ℤ)) := by
  apply HalfOpenLatticeBox.ext <;> funext j <;> by_cases hj : j = i
  all_goals first
    | subst j; simp [compactRelocationRun, compactRelocationHull, HalfOpenLatticeBox.axisSlab]
    | simp [compactRelocationRun, compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_of_ne hj]

/-- Both endpoint corrections inherit the exact same common routing. -/
def CommonIntervalOwnerRouting.compactRelocationRun {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4} {D : ℕ}
    {V : Type*} [Fintype V] {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P (compactRelocationHull B i D) i owner)
    (hB : B.lower i ≤ B.upper i) (upper : Bool) :
    CommonIntervalOwnerRouting F x P (ContinuousRectangleTilings.compactRelocationRun B i D upper) i owner := by
  let start := if upper then B.upper i else B.lower i
  have hlo : (compactRelocationHull B i D).lower i ≤ start := by
    simpa only [compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_self] using
      (show B.lower i ≤ start by dsimp only [start]; split <;> omega)
  have hhi : start + (D : ℤ) ≤ (compactRelocationHull B i D).upper i := by
    simpa only [compactRelocationHull, HalfOpenLatticeBox.axisSlab, Function.update_self] using
      (show start + (D : ℤ) ≤ B.upper i + (D : ℤ) by dsimp only [start]; split <;> omega)
  let U := T.restrict_axisSlab start (start + (D : ℤ)) hlo hhi
  refine { weight := T.weight, adjacent := ?_, transverse := T.transverse, balance := ?_ }
  · rw [compactRelocationRun_slab_hull]
    exact U.adjacent
  · rw [compactRelocationRun_slab_hull]
    exact U.balance

@[simp]
theorem CommonIntervalOwnerRouting.compactRelocationRun_weight {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4} {D : ℕ}
    {V : Type*} [Fintype V] {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P (compactRelocationHull B i D) i owner)
    (hB : B.lower i ≤ B.upper i) (upper : Bool) :
    (T.compactRelocationRun hB upper).weight = T.weight := rfl







/-- The compact source chart bounds the number of common routing vertices,
independently of how far the selected residue slot lies in the stratum. -/
theorem compactRelocation_commonSlots_card_le {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (i : Fin 4) (D A : ℕ) (p : Site 4)
    (hB : B.lower i < B.upper i)
    (hNear : ∀ z ∈ B.cells, CoordinateDistLE (A * F.scale) z p) :
    Fintype.card (CommonIntervalSlot F x (compactRelocationHull B i D) i) ≤ actualCoarseChartBound 4 A := by
  classical
  let W := compactRelocationHull B i D
  have hLo : W.lower i = B.lower i := by simp [W, compactRelocationHull, HalfOpenLatticeBox.axisSlab]
  have hEq : literalSliceBox W i (W.lower i) = literalSliceBox B i (B.lower i) := by
    rw [hLo]
    exact literalSlice_axisSlab B i _ _ _
  have hs : actualCarrierSlots F x (runGeometryCells (literalSliceBox W i (W.lower i))) ⊆
      nearbyAssignedBoxes F x A p := by
    rw [hEq]
    intro E hE
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hE
    have hz' := (mem_runGeometryCells _ _).mp hz
    have hzB := ((mem_literalSliceBox B i (B.lower i) ⟨le_rfl, hB⟩ z).mp hz').1
    exact nearbyAssignedBoxes_mem F x A p z (hNear z hzB)
  change Fintype.card ↥(actualCarrierSlots F x (runGeometryCells (literalSliceBox W i (W.lower i)))) ≤ _
  rw [Fintype.card_coe]
  exact (Finset.card_le_card hs).trans (nearbyAssignedBoxes_card_le F x A p)



























end ContinuousRectangleTilings


