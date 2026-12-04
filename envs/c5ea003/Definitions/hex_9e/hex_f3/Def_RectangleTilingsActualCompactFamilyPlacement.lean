-- Prove2me | Definitions.hex_9e.hex_f3.Def_RectangleTilingsActualCompactFamilyPlacement
-- name    : RectangleTilingsActualCompactFamilyPlacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:01:20.922488+00:00
-- url     : https://prove2.me/theorems/9ef3d43e-d020-5462-90aa-2af7593db24d
-- title:
--   RectangleTilingsActualCompactFamilyPlacement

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
import Definitions.hex_c0.hex_c7.Def_RectangleTilingsActualOrthantAggregation
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_d3.hex_fd.Def_RectangleTilingsActualSelectedCorePadding
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_17.hex_59.Def_RectangleTilingsProtectedCorePlacement
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_6a.hex_3c.Def_RectangleTilingsActualPaletteCapacity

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

def finiteSupportIndex {ι : Type*} (S : Finset ι) (bound : ℕ) (h : S.card ≤ bound) :
    ↥S → Fin bound := fun j =>
  ⟨(Fintype.equivFin ↥S j).val, by
    have hcard : Fintype.card ↥S ≤ bound := by simpa only [Fintype.card_coe] using h
    exact lt_of_lt_of_le (Fintype.equivFin ↥S j).isLt hcard⟩



structure ActualPrivateCompactComponent {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (P : Finset (Box 4))
    (M padding extent pitch clearance : ℕ) (B : HalfOpenLatticeBox 4) (slot : ℕ) where
  stratum : ActualAtomicStratum F x B (actualCoreCuts F x B)
  junction : Site 4
  levels : ∀ i ∈ actualCoreCuts F x B, junction i ∈ actualEndpointLevels F x 3 B.lower i
  placement : ProtectedCoreRelocation M B stratum.box (actualCorePaletteBase stratum junction)
    extent pitch clearance padding (actualCoreCuts F x B) slot
  original_tiling : FiniteRegionTiling P (runGeometryCells B)
  original_minimum : ∀ i, (padding : ℤ) ≤ B.upper i - B.lower i
  original_bound : ∀ i, B.upper i - B.lower i ≤ (extent : ℤ)
  original_padding : ∀ i level, level ∈ actualEndpointLevels F x 3 B.lower i →
    (B.lower i = level ∨ (padding : ℤ) ≤ |B.lower i - level|) ∧
      (B.upper i = level ∨ (padding : ℤ) ≤ |B.upper i - level|)

namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}

def packet (T : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot) :
    ActualProtectedPositivePacket F x P 3 3 extent pitch clearance B.lower slot (.core (actualCoreCuts F x B)) :=
  T.placement.toActualProtectedPositivePacket_of_cut_levels T.stratum T.junction T.levels T.original_tiling





end ActualPrivateCompactComponent





end ContinuousRectangleTilings


