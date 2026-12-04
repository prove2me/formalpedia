-- Prove2me | Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
-- name    : RectangleTilingsCoherentRunCompression
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T03:58:03.246947+00:00
-- url     : https://prove2.me/theorems/8ad1b927-7939-55f7-ab86-e9dd38db675a
-- title:
--   RectangleTilingsCoherentRunCompression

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
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Tactic.Linarith
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7e.hex_5b.Def_RectangleTilingsMacroWeights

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

def literalBoxIntersection {d : ℕ} (B D : HalfOpenLatticeBox d) : HalfOpenLatticeBox d :=
  ⟨fun i => max (B.lower i) (D.lower i), fun i => min (B.upper i) (D.upper i)⟩

theorem mem_literalBoxIntersection {d : ℕ} (B D : HalfOpenLatticeBox d) (z : Site d) :
    z ∈ (literalBoxIntersection B D).cells ↔ z ∈ B.cells ∧ z ∈ D.cells := by
  simp only [HalfOpenLatticeBox.cells, literalBoxIntersection, max_le_iff, lt_min_iff]
  aesop

theorem runGeometryCells_literalBoxIntersection {d : ℕ} (B D : HalfOpenLatticeBox d) :
    runGeometryCells (literalBoxIntersection B D) = runGeometryCells B ∩ runGeometryCells D := by
  ext z
  simp only [Finset.mem_inter, mem_runGeometryCells, mem_literalBoxIntersection]



namespace VariableRunTemplate

variable {d M base h0 : ℕ} {C : AlignedAnchorClass d} (T : VariableRunTemplate C M base h0)

def piece (e : MacroVariant d) : HalfOpenLatticeBox d :=
  runGeometryPiece C.origin T.core (fun i => M * T.tails i) e









end VariableRunTemplate

















/-- A common physical routing for an exact literal interval. Its vertices
are the real owners in the bottom slice; its supports remain valid at
every height, and no preferred slice-dependent transfer is selected. -/
abbrev CommonIntervalSlot {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (B : HalfOpenLatticeBox 4) (i : Fin 4) :=
  ↥(actualCarrierSlots F x (runGeometryCells (literalSliceBox B i (B.lower i))))

structure CommonIntervalOwnerRouting {nearFactor gap : ℕ} {V : Type*} [Fintype V]
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (P : Finset (Box 4)) (B : HalfOpenLatticeBox 4) (i : Fin 4)
    (owner : V → HalfOpenLatticeBox 4) where
  weight : V → V → RectangleChargeRing (deleteAxisPalette P i)
  adjacent : ∀ D E, weight D E ≠ 0 → ∀ z, B.lower i ≤ z → z < B.upper i →
    ActualCarrierOwnersAdjacent F x (runGeometryCells (literalSliceBox B i z)) (owner D) (owner E)
  transverse : ∀ D E, weight D E ≠ 0 → ∃ j, j ≠ i ∧
    ((owner D).upper j = (owner E).lower j ∨ (owner E).upper j = (owner D).lower j) ∧
      ∀ k ≠ j, max ((owner D).lower k) ((owner E).lower k) < min ((owner D).upper k) ((owner E).upper k)
  balance : ∀ z, B.lower i ≤ z → z < B.upper i → ∀ D,
    (∑ E, weight E D) - (∑ E, weight D E) =
      finiteRegionCharge (deleteAxisPalette P i)
        (projectedRegionSlice i z (actualCarrierFragment F x (runGeometryCells B) (owner D)))





end ContinuousRectangleTilings


