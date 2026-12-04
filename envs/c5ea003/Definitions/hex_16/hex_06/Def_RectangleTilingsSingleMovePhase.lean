-- Prove2me | Definitions.hex_16.hex_06.Def_RectangleTilingsSingleMovePhase
-- name    : RectangleTilingsSingleMovePhase
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T09:00:40.462805+00:00
-- url     : https://prove2.me/theorems/1606e9b3-3dc7-5d9b-8a06-e56554f420d4
-- title:
--   RectangleTilingsSingleMovePhase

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
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Definitions.hex_e1.hex_08.Def_RectangleTilingsGroupedTargetBlockFamily
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_2b.hex_02.Def_RectangleTilingsForeignPaddingSeparation
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_e2.hex_73.Def_RectangleTilingsDirectionalAdmissibility
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_ff.hex_74.Def_RectangleTilingsPhaseWrapperRestore
import Definitions.hex_75.hex_52.Def_RectangleTilingsPhaseStationaryCells
import Definitions.hex_c7.hex_3c.Def_RectangleTilingsPhaseCapWrapperCharge
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_e2.hex_04.Def_RectangleTilingsActualPhaseStationaryCatalogue
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_2b.hex_19.Def_RectangleTilingsSelectedLiteralPhaseWindow
import Definitions.hex_96.hex_f5.Def_RectangleTilingsFullHeightParkingFrames
import Definitions.hex_4a.hex_53.Def_RectangleTilingsSingleMoveChargeReadback
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Lift the fixed-mesh one-channel movement through the actual
normal blocks of a phase. The moving ports retain their full original
support, and the positive shell restores the literal continuing lanes. -/

set_option autoImplicit false
set_option maxHeartbeats 11000000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure SingleMoveBlockGeometry
    (minimum bound gap depth mesh : ℕ) (time : ℤ) (height : ℕ)
    (region : Finset (Site 3)) (input output : HalfOpenLatticeBox 3) (active : Prop) where
  chart : ExteriorFatChart (mesh : ℤ) region
  start : Fin chart.count
  finish : Fin chart.count
  full : ∀ v, (chart.cell v).lower 0 = time ∧ (chart.cell v).upper 0 = time + (height : ℤ)
  terminalSep : input.SeparatedBy output (gap : ℤ)
  terminal : ∀ b : Bool, active →
    let B := chart.cell (if b then finish else start)
    let H := if b then output else input
    H.IsNestedIn B ∧
      (∀ j, (minimum : ℤ) ≤ H.upper j - H.lower j ∧ H.upper j - H.lower j ≤ (bound : ℤ)) ∧
      ((H.lower 0 = B.lower 0 ∨ (gap : ℤ) ≤ H.lower 0 - B.lower 0) ∧
        (H.upper 0 = B.upper 0 ∨ (gap : ℤ) ≤ B.upper 0 - H.upper 0)) ∧
      (∀ j ≠ 0, B.lower j + (depth : ℤ) ≤ H.lower j ∧ H.upper j + (depth : ℤ) ≤ B.upper j)



end ContinuousRectangleTilings


