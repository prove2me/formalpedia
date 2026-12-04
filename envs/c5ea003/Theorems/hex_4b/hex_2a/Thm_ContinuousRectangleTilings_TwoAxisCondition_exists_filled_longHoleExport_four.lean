-- Prove2me | Theorems.hex_4b.hex_2a.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_filled_longHoleExport_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_filled_longHoleExport_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T07:53:25.553905+00:00
-- url     : https://prove2.me/theorems/4b2a0b9f-97f1-5b23-ac90-4635e0e6add1
-- title:
--   A positive export from a filled long-hole wrapper
-- statement:
--   Given a bounded three-dimensional cross-section of a long hole, a suitable periodic wrapper and a protected face frame, the theorem produces a directed packet carrying the actual hole charge. The packet extrusion tiles and its inside fragments can be left open along with the hole while the rest of the wrapper tiles.
-- source:
--   Lean project Theorems/RectangleTilingsFilledLongHoleExport.lean, lines 15–120. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_38.hex_2f.Def_RectangleTilingsRoutedPhysicalFiller
import Definitions.hex_ef.hex_13.Def_RectangleTilingsBoundedPhysicalHoleFiller
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Fill a long original-coordinate wrapper with its literal face export. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open BoundedHoleSchedule RoutedFragmentHoles

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_filled_longHoleExport_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (i : Fin 4) :
    ∃ D : ℕ, 0 < D ∧ ∀ (M : ℕ+) (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)),
      D ≤ (M : ℕ) → ∃ minimum a K : ℕ, 0 < minimum ∧ minimum ≤ a ∧
      ∀ bound : ℕ, ∃ room gap : ℕ,
      ∀ (B cap physical : HalfOpenLatticeBox 3) (periodAxis : Fin 3),
      (∀ j, (room : ℤ) ≤ B.upper j - B.lower j) →
      ((M : ℕ) : ℤ) ∣ B.upper periodAxis - B.lower periodAxis →
      physical.IsNestedIn B →
      (∀ j, (minimum : ℤ) ≤ physical.upper j - physical.lower j ∧
        physical.upper j - physical.lower j ≤ (bound : ℤ)) →
      (∀ j, (physical.lower j = B.lower j ∨ (gap : ℤ) ≤ physical.lower j - B.lower j) ∧
        (physical.upper j = B.upper j ∨ (gap : ℤ) ≤ B.upper j - physical.upper j)) →
      ∀ (W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) (a * (M : ℕ) + gap) false true),
      Disjoint W.frame.box.finsetCells physical.finsetCells →
      (∀ j, j ≠ W.frame.axis → 2 * (gap : ℤ) +
        ((K * (a * (M : ℕ) + (M : ℕ) + gap) : ℕ) : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j) →
      ∀ (start : ℤ) (length : ℕ), (M : ℕ) ∣ length →
      let Q := ContinuousRectangleTilings.deleteAxisPalette P i
      ∃ T : DirectedFacePacket (K := K) Q (W.trim (a * (M : ℕ)) gap le_rfl)
          (finiteRegionCharge Q physical.finsetCells) gap,
        let inside := B.finsetCells ∩ T.region
        let whole := extrudedRegion i start length B.finsetCells
        let hole := extrudedRegion i start length physical.finsetCells
        let exported := extrudedRegion i start length inside
        FiniteRegionTiling P (extrudedRegion i start length T.region) ∧
        Disjoint hole exported ∧ (hole ∪ exported) ⊆ whole ∧
        FiniteRegionTiling P (whole \ (hole ∪ exported)) := by sorry
