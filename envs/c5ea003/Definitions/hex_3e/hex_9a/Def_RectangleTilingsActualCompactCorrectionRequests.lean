-- Prove2me | Definitions.hex_3e.hex_9a.Def_RectangleTilingsActualCompactCorrectionRequests
-- name    : RectangleTilingsActualCompactCorrectionRequests
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:02:30.864522+00:00
-- url     : https://prove2.me/theorems/3e9a932a-77d3-5def-9646-f1c766c5b7ac
-- title:
--   RectangleTilingsActualCompactCorrectionRequests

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
import Definitions.hex_8f.hex_2f.Def_RectangleTilingsActualCompactCorrectionGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_3a.hex_1b.Def_RectangleTilingsActualCompactRequests
import Definitions.hex_9e.hex_f3.Def_RectangleTilingsActualCompactFamilyPlacement
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_ee.hex_c1.Def_RectangleTilingsSignedPalettes
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_17.hex_59.Def_RectangleTilingsProtectedCorePlacement
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_6a.hex_3c.Def_RectangleTilingsActualPaletteCapacity
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata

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

def boundedFintypeIndex (α : Type*) [Fintype α] (bound : ℕ) (h : Fintype.card α ≤ bound) :
    α → Fin bound := fun x => ⟨(Fintype.equivFin α x).val,
      lt_of_lt_of_le (Fintype.equivFin α x).isLt h⟩







def ActualCompactCorrectionRequest {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot) : Type :=
  Σ i : Fin 4, Bool ×
    (CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis ×
      CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis)

instance {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot) :
    Fintype (ActualCompactCorrectionRequest C) := by
  unfold ActualCompactCorrectionRequest
  infer_instance

namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}

def correctionRequestCode (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (hpos : ∀ j, B.lower j < B.upper j) : ActualCompactCorrectionRequest C →
      Fin 4 × Bool × Fin (actualCoarseChartBound 4 3) × Fin (actualCoarseChartBound 4 3) :=
  fun r => (r.1, r.2.1,
    boundedFintypeIndex _ _ (C.move_commonSlots_card_le r.1 hpos) r.2.2.1,
    boundedFintypeIndex _ _ (C.move_commonSlots_card_le r.1 hpos) r.2.2.2)





end ActualPrivateCompactComponent

def actualCompactFamilyCorrectionCode
    {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (T : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i) :
    (Σ j : ↥S, ActualCompactCorrectionRequest (T j)) →
      Fin bound × Fin 4 × Bool × Fin (actualCoarseChartBound 4 3) × Fin (actualCoarseChartBound 4 3) :=
  fun r => (finiteSupportIndex S bound hcard r.1, (T r.1).correctionRequestCode (hpos r.1.val r.1.property) r.2)





def actualCompactFamilyCorrectionDecoration
    {nearFactor gap M padding extent pitch clearance : ℕ} {P : Finset (Box 4)}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {ι : Type*} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (slot : ↥S → ℕ)
    (T : ∀ j : ↥S, ActualPrivateCompactComponent F x P M padding extent pitch clearance (B j.val) (slot j))
    (bound : ℕ) (hcard : S.card ≤ bound)
    (hpos : ∀ j ∈ S, ∀ i, (B j).lower i < (B j).upper i) :
    (Σ j : ↥S, ActualCompactCorrectionRequest (T j)) → JointPaletteDecoration bound (actualCoarseChartBound 4 3) :=
  fun r => Sum.inr (Sum.inr (actualCompactFamilyCorrectionCode S B slot T bound hcard hpos r))



end ContinuousRectangleTilings


