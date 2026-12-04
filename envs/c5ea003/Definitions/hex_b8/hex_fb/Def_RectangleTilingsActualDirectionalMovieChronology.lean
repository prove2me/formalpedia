-- Prove2me | Definitions.hex_b8.hex_fb.Def_RectangleTilingsActualDirectionalMovieChronology
-- name    : RectangleTilingsActualDirectionalMovieChronology
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:34:07.142182+00:00
-- url     : https://prove2.me/theorems/b8fb9530-f3b8-5fe2-a40b-429514701b2e
-- title:
--   RectangleTilingsActualDirectionalMovieChronology

import Mathlib.Data.Finset.Sort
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.GetD
import Mathlib.Data.Multiset.Powerset
import Definitions.hex_e2.hex_51.Def_RectangleTilingsLiteralMovieParameters
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! A bounded literal chronology selected from the original physical holes. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

structure ActualDirectionalMovieChronology {ι β : Type*} (P : Finset (Box 4))
    (A : HalfOpenLatticeBox 4) (I : Finset ι) (hole : ι → HalfOpenLatticeBox 4)
    (movie : Fin 4) (M : ℕ+) (kind : ι → DirectionalHoleKind movie)
    (bands : Finset β) (band : β → EventInterval) (bottom top length gap countBound : ℕ) where
  lo : ℤ
  active : Finset ι
  chronology : LiteralMovieChronology (A.lower movie + (bottom : ℤ)) (A.upper movie - (top : ℤ)) M
  count_le : chronology.count ≤ 6 * countBound + 3
  collector : Fin chronology.count
  collector_lower : (chronology.cell collector).lower = lo
  collector_upper : (chronology.cell collector).upper = lo + (length : ℤ)
  event_cells : ∀ p ∈ bands, ∃ k < chronology.count, chronology.cell k = band p
  within : A.lower movie + (bottom : ℤ) ≤ lo ∧ lo + (length : ℤ) ≤ A.upper movie - (top : ℤ)
  collector_right_margin : lo + (length : ℤ) + (gap : ℤ) ≤ A.upper movie - (top : ℤ)
  lower_phase : lo ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)]
  upper_phase : lo + (length : ℤ) ≡ A.lower movie + (bottom : ℤ) [ZMOD (M : ℤ)]
  run_clear : ∀ p ∈ bands,
    lo + (length : ℤ) + (gap : ℤ) ≤ runBandLower A movie bottom (band p) ∨
      runBandUpper A movie top (band p) + (gap : ℤ) ≤ lo
  active_subset : active ⊆ I
  active_nonrun : ∀ p ∈ active, (kind p).isBaseRun = false
  active_exact : ∀ p ∈ I, ∀ z : ℤ, lo ≤ z → z < lo + (length : ℤ) →
    (((hole p).lower movie ≤ z ∧ z < (hole p).upper movie) ↔ p ∈ active)
  physical_readback :
    extrudedRegion movie lo length ((projectedLatticeBox A movie).finsetCells \
      active.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells)) =
      (A.finsetCells \ I.biUnion (fun p => (hole p).finsetCells)) ∩
        extrudedRegion movie lo length (projectedLatticeBox A movie).finsetCells
  projected_neutral :
    finiteRegionCharge (deleteAxisPalette P movie) ((projectedLatticeBox A movie).finsetCells \
      active.biUnion (fun p => (projectedLatticeBox (hole p) movie).finsetCells)) = 0



end ContinuousRectangleTilings


