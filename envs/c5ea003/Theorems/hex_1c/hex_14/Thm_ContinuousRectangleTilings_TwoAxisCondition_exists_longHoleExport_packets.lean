-- Prove2me | Theorems.hex_1c.hex_14.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_longHoleExport_packets
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_longHoleExport_packets
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T04:25:44.324769+00:00
-- url     : https://prove2.me/theorems/1c141a83-f59f-5745-b7f8-63eea32ed138
-- title:
--   Directed long-hole packets with exact projected balance
-- statement:
--   For a bounded projected hole and a suitable adjacent face frame, the theorem chooses a uniformly bounded directed packet whose inside fragments make the projected wrapper complement neutral. The whole packet tiles when extruded through the periodic long direction. A positive fill of that projected complement lifts to the claimed literal wrapper fill.
-- source:
--   Lean project Theorems/RectangleTilingsLongHoleExport.lean, lines 18–95. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, directional filling and local geometry (lines 194–204).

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
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_89.hex_12.Def_RectangleTilingsFatFaceClearance
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_df.hex_68.Def_RectangleTilingsFatFaceFrames
import Definitions.hex_97.hex_b6.Def_RectangleTilingsFatComplexRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Positively export a non-transport long hole on its literal support. -/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_longHoleExport_packets {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (i : Fin 4) (M a : ℕ) (hMpos : 0 < M) (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ M) :
    let Q := ContinuousRectangleTilings.deleteAxisPalette P i
    ∃ K : ℕ, ∀ (B cap physical : HalfOpenLatticeBox 3) (periodAxis : Fin 3) (gap : ℕ),
      ∀ (W : OrientedFatFaceFrame (fun b : Bool => if b then cap else B) (a * M + gap) false true),
      (∀ j, B.lower j ≤ B.upper j) → (M : ℤ) ∣ B.upper periodAxis - B.lower periodAxis →
      physical.finsetCells ⊆ B.finsetCells →
      Disjoint W.frame.box.finsetCells physical.finsetCells →
      (∀ j, j ≠ W.frame.axis → 2 * (gap : ℤ) +
        ((K * (a * M + M + gap) : ℕ) : ℤ) ≤ W.frame.box.upper j - W.frame.box.lower j) →
      ∀ (start : ℤ) (length : ℕ), M ∣ length →
      ∃ T : DirectedFacePacket (K := K) Q (W.trim (a * M) gap le_rfl)
          (finiteRegionCharge Q physical.finsetCells) gap,
        let inside := B.finsetCells ∩ T.region
        let whole := extrudedRegion i start length B.finsetCells
        let hole := extrudedRegion i start length physical.finsetCells
        let exportedPort := extrudedRegion i start length inside
        FiniteRegionTiling P (extrudedRegion i start length T.region) ∧
        Disjoint hole exportedPort ∧ (hole ∪ exportedPort) ⊆ whole ∧
        finiteRegionCharge Q (B.finsetCells \ (physical.finsetCells ∪ inside)) = 0 ∧
        (FiniteRegionTiling Q (B.finsetCells \ (physical.finsetCells ∪ inside)) →
          FiniteRegionTiling P (whole \ (hole ∪ exportedPort))) := by sorry
