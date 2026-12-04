-- Prove2me | Theorems.hex_c0.hex_4c.Thm_ContinuousRectangleTilings_TwoAxisCondition_finish_phaseCollector_with_caps_four
-- name    : ContinuousRectangleTilings.TwoAxisCondition.finish_phaseCollector_with_caps_four
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T11:14:18.613481+00:00
-- url     : https://prove2.me/theorems/c04cd6f0-41be-51f7-9b99-ddb3972de524
-- title:
--   Finishing a phase collector with its two caps
-- statement:
--   A positive central phase exterior and a positive projected cap-and-middle wrapper filler give a positive tiling of the full four-dimensional phase region. The final omissions are exactly the target channels, the extruded foreign stock and the original physical columns.
-- source:
--   Lean project Theorems/RectangleTilingsPhaseCollectorAssembly.lean, lines 11–101. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Stitch an arbitrary-residue phase collector from its literal positive charts. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

theorem ContinuousRectangleTilings.TwoAxisCondition.finish_phaseCollector_with_caps_four {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (movie : Fin 4) (axis : Fin 3) (M : ℕ+)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ))
    (A : HalfOpenLatticeBox 3) (time : ℤ) (height : ℕ) (hHeight : (M : ℕ) ∣ height)
    (start : ℤ) (blocks : ℕ) (hAL : A.lower axis ≤ start)
    (hAU : start + ((blocks * (M : ℕ) : ℕ) : ℤ) ≤ A.upper axis)
    (hOrdered : ∀ j, A.lower j ≤ A.upper j) (middle physical foreign : Finset (Site 3))
    (target : Finset (Site 4)) :
    let normal := movie.succAbove axis
    let finish := start + ((blocks * (M : ℕ) : ℕ) : ℤ)
    let cap := phaseCapCells A axis start finish
    let wrapper := cap ∪ middle
    let Q := ContinuousRectangleTilings.deleteAxisPalette P movie
    let full := extrudedBox movie time height A
    let blocked := extrudedRegion movie time height (wrapper ∪ foreign)
    let central := extrudedRegion normal start (blocks * (M : ℕ)) (projectedLatticeBox full normal).finsetCells
    middle ⊆ (A.axisSlab axis start finish).finsetCells →
    finiteRegionCharge Q middle = 0 →
    physical ⊆ wrapper →
    finiteRegionCharge Q (A.finsetCells \ physical) = 0 →
    Disjoint physical foreign →
    finiteRegionCharge Q (wrapper ∩ foreign) = 0 →
    Disjoint target (extrudedRegion movie time height wrapper) →
    (finiteRegionCharge Q ((wrapper \ physical) \ foreign) = 0 →
      FiniteRegionTiling Q ((wrapper \ physical) \ foreign)) →
    FiniteRegionTiling P (central \ ((blocked.filter fun u => start ≤ u normal ∧ u normal < finish) ∪ target)) →
    FiniteRegionTiling P
      (full.finsetCells \ ((target ∪ extrudedRegion movie time height foreign) ∪ extrudedRegion movie time height physical)) := by sorry
