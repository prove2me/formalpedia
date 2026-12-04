-- Prove2me | Theorems.hex_40.hex_25.Thm_ContinuousRectangleTilings_DirectedFacePacket_stretch_inside_longRunExit
-- name    : ContinuousRectangleTilings.DirectedFacePacket.stretch_inside_longRunExit
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:57:47.148744+00:00
-- url     : https://prove2.me/theorems/40257702-3084-5b08-a410-8efec4d81e5c
-- title:
--   Stretching literal face exports to an actual long-run exit
-- statement:
--   Given a directed projected face packet in the contracted long-run geometry and a positive fill outside its inside fragments, the theorem constructs the actual exit ports in the larger physical box. The ports span the slab, reach the chosen exit face and retain the specified width, separation and disjointness. The region outside the original run and these ports has a finite tiling.
-- source:
--   Lean project Theorems/RectangleTilingsStretchedLongRunExit.lean, lines 15–165. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and long-hole endpoint geometry (lines 194–204).

import Mathlib.Data.Fintype.EquivFin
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
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Definitions.hex_5b.hex_05.Def_RectangleTilingsFaceFragmentBoxes
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_67.hex_58.Def_RectangleTilingsContractionFreeRunFrames
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_32.hex_ec.Def_RectangleTilingsExactRegionStretch
import Definitions.hex_4d.hex_a5.Def_RectangleTilingsSingleHoleContraction
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read an export inside a chosen projected face window after the
single-hole contraction is stretched back to the physical box. -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.DirectedFacePacket.stretch_inside_longRunExit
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
      FiniteRegionTiling P (boxCells \ (physicalCells ∪ kept)) := by sorry
