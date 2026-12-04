-- Prove2me | Theorems.hex_3a.hex_8e.Thm_ContinuousRectangleTilings_TwoAxisCondition_phaseProjectedStationary_domain_readback_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.phaseProjectedStationary_domain_readback_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:45:44.300947+00:00
-- url     : https://prove2.me/theorems/3a8e5280-c7a0-57df-8c93-3aea391ae618
-- title:
--   Projected stationary phase domain and its charge
-- statement:
--   At an aligned cut in a stationary phase extrusion, the actual projected slice is the ambient projection minus exactly the boxes active for the entire period block. This projected domain has zero charge.
-- source:
--   Lean project Theorems/RectangleTilingsPhaseProjectedStationaryDomain.lean, lines 28–106. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192).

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
import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Recover the exact projected domain at each phase block, even when
the stationary cells were chosen with shared internal faces. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.phaseProjectedStationary_domain_readback_four
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    {ι : Type} (I : Finset ι) (C : ι → HalfOpenLatticeBox 3)
    (A : HalfOpenLatticeBox 3) (movie : Fin 4) (axis : Fin 3)
    (time : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height)
    (start finish anchor z : ℤ)
    (hStart : A.lower axis ≤ start) (hFinish : finish ≤ A.upper axis)
    (hAt : start ≤ z ∧ z < finish) (hPhase : z ≡ anchor [ZMOD (M : ℤ)])
    (hAligned : ∀ p ∈ I, max start ((C p).lower axis) ≡ anchor [ZMOD (M : ℤ)] ∧
      min finish ((C p).upper axis) ≡ anchor [ZMOD (M : ℤ)]) :
    let target := movie.succAbove axis
    let ambient := extrudedBox movie time height A
    let lifted (p : ι) := extrudedBox movie time height (C p)
    let lower (p : ι) := max start ((lifted p).lower target)
    let upper (p : ι) := min finish ((lifted p).upper target)
    let projected (p : ι) := projectedLatticeBox (phaseNormalClip (lifted p) target start finish) target
    let active := I.filter fun p => lower p ≤ z ∧ z + (M : ℤ) ≤ upper p
    let removed := I.biUnion fun p => (C p).finsetCells
    let domain := (projectedLatticeBox ambient target).finsetCells \ active.biUnion (fun p => (projected p).finsetCells)
    projectedRegionSlice target z (extrudedRegion movie time height (A.finsetCells \ removed)) = domain ∧
      finiteRegionCharge (ContinuousRectangleTilings.deleteAxisPalette P target) domain = 0 := by sorry
