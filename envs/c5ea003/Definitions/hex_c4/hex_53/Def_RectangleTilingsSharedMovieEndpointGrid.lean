-- Prove2me | Definitions.hex_c4.hex_53.Def_RectangleTilingsSharedMovieEndpointGrid
-- name    : RectangleTilingsSharedMovieEndpointGrid
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:45:34.517377+00:00
-- url     : https://prove2.me/theorems/c4533334-1405-509b-8727-ca181ae74e76
-- title:
--   RectangleTilingsSharedMovieEndpointGrid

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
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_30.hex_e5.Def_RectangleTilingsOuterCapEndpointArrays
import Definitions.hex_ea.hex_51.Def_RectangleTilingsProtectedFinalArrayCapStage
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_ca.hex_72.Def_RectangleTilingsAuxiliaryPrimitiveBoundary
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_a2.hex_de.Def_RectangleTilingsPrefixOutputArrays
import Definitions.hex_df.hex_25.Def_RectangleTilingsOpenCornerAbsorption
import Definitions.hex_34.hex_34.Def_RectangleTilingsStationaryCollarExports
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_34.hex_0a.Def_RectangleTilingsNetworkPrefixPositivePieces
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_11.hex_c9.Def_RectangleTilingsPositiveExteriorFaceHoles
import Definitions.hex_73.hex_32.Def_RectangleTilingsChartAuxiliaryCover
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_62.hex_22.Def_RectangleTilingsSelectedArrayUpdates
import Definitions.hex_d2.hex_9a.Def_RectangleTilingsLiteralMoviePortsUnion
import Definitions.hex_34.hex_be.Def_RectangleTilingsArrayStripTiming
import Definitions.hex_81.hex_89.Def_RectangleTilingsPhysicalMovieEvents
import Definitions.hex_ba.hex_fd.Def_RectangleTilingsLocalCohortOutlet
import Definitions.hex_1e.hex_30.Def_RectangleTilingsSparseRegularEndpointCuts
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e5.hex_57.Def_RectangleTilingsAttachExteriorCharts
import Definitions.hex_a5.hex_7e.Def_RectangleTilingsForeignGridAttachment
import Definitions.hex_38.hex_f0.Def_RectangleTilingsProtectedFixedOutsideArrayMachine
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Reserve both boundary-cap rooms and every event room in a common
literal grid before the outside carrier inventories are emitted. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray

open scoped Classical

abbrev MovieEndpointTag (M : ℕ+) (events : ℕ) :=
  Option (Fin events) × Bool × Fin (M : ℕ)

def movieEndpointRow {M : ℕ+} {events : ℕ} (t : MovieEndpointTag M events) : Fin ((M : ℕ) + 1) :=
  if t.2.1 then t.2.2.succ else 0

def movieEndpointColumn {M : ℕ+} {events : ℕ} (t : MovieEndpointTag M events) : Fin ((M : ℕ) + 1) :=
  if t.2.1 then 0 else t.2.2.succ

structure SharedMovieEndpointGrid {ι : Type} (M : ℕ+) (events : ℕ)
    (A : HalfOpenLatticeBox 3) (I : Finset ι) (O : ι → HalfOpenLatticeBox 3)
    (side width depth margin outerMargin guard : ℕ) where
  machine : HalfOpenLatticeBox 3
  room : MovieEndpointTag M events → HalfOpenLatticeBox 3
  nested : machine.IsNestedIn A
  lateralSize : ∀ j ≠ (2 : Fin 3), machine.upper j = machine.lower j + (((M : ℕ) + 1 : ℕ) : ℤ) * (width : ℤ)
  depthSize : machine.upper 2 - machine.lower 2 = (depth : ℤ)
  machinePeriodic : ∀ j, (M : ℤ) ∣ machine.upper j - machine.lower j
  wall : ∀ j, A.lower j + (outerMargin : ℤ) ≤ machine.lower j ∧ machine.upper j + (outerMargin : ℤ) ≤ A.upper j
  originalAvoid : ∀ r ∈ I, machine.SeparatedBy (O r) (guard : ℤ)
  roomWidth : ∀ i j, (room i).upper j - (room i).lower j = (side : ℤ)
  roomNested : ∀ i, (room i).IsNestedIn machine
  strips : ∀ t j (S : HalfOpenLatticeBox 3),
    (S = arrayGridStrip machine 0 width (movieEndpointRow t).val ∨
      S = arrayGridStrip machine 1 width (movieEndpointColumn t).val) →
    S.lower j + (margin : ℤ) ≤ (room t).lower j ∧ (room t).upper j + (margin : ℤ) ≤ S.upper j
  roomPair : Pairwise fun i j => (room i).SeparatedBy (room j) (margin : ℤ)



namespace SharedMovieEndpointGrid

variable {ι : Type} {M : ℕ+} {events : ℕ}
  {A : HalfOpenLatticeBox 3} {I : Finset ι} {O : ι → HalfOpenLatticeBox 3}
  {side width depth margin outerMargin guard : ℕ}
  (X : SharedMovieEndpointGrid M events A I O side width depth margin outerMargin guard)
  {P : Finset (Box 4)} {movie : Fin 4} {scale : ℕ}





end SharedMovieEndpointGrid

end ContinuousRectangleTilings.ProjectedArray


