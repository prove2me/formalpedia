-- Prove2me | Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
-- name    : RectangleTilingsRealizedUpperCapMachine
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:57:10.887637+00:00
-- url     : https://prove2.me/theorems/e323fd45-37d4-5d90-85a9-86b93ac456df
-- title:
--   RectangleTilingsRealizedUpperCapMachine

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
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_a1.hex_2d.Def_RectangleTilingsOutsideArrayEndpoints
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_79.hex_af.Def_RectangleTilingsMixedCapCollars
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_8d.hex_9f.Def_RectangleTilingsCapCollarPrimitives
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_e8.hex_a0.Def_RectangleTilingsArrayGridPlacement
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Run the actual cap-array machine on the augmented realized upper
cap. Its positive stage omits exactly the original realized physical
cap, and its unchanged literal outlets clear complete neighboring event
guards, including actual long run reserves. -/

set_option autoImplicit false
set_option maxHeartbeats 7000000
noncomputable section

namespace ContinuousRectangleTilings
open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {R : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}

structure UpperCapMachineOutput {κ : Type}
    (Y : UpperCapLookahead X R regularGuard lookWidth lookReach)
    (scale aperture arrayBound portBound : ℕ) (guard : ℤ)
    (O : κ → HalfOpenLatticeBox 3) (obstacles : Finset κ)
    (rows cols width depth side margin arrayGap machineGap n : ℕ)
    (row : Fin n → Fin rows) (col : Fin n → Fin cols) where
  machine : HalfOpenLatticeBox 3
  cell : Fin n → HalfOpenLatticeBox 3
  array : ArrayBoundary P movie scale
  channels : Finset (Site 4)
  ports : LiteralMoviePorts M movie (A.upper movie - (top : ℤ)) (aperture + (M : ℕ)) portBound false channels
  machine_size : ∀ j, machine.upper j - machine.lower j = (![rows * width, cols * width, depth] j : ℤ)
  machine_avoid : ∀ q ∈ obstacles, machine.SeparatedBy (O q) (machineGap : ℤ)
  cell_nested : ∀ q, (cell q).IsNestedIn machine
  cell_size : ∀ q j, (cell q).upper j - (cell q).lower j = (side : ℤ)
  cell_strips : ∀ q j (T : HalfOpenLatticeBox 3),
    (T = arrayGridStrip machine 0 width (row q).val ∨ T = arrayGridStrip machine 1 width (col q).val) →
    T.lower j + (margin : ℤ) ≤ (cell q).lower j ∧ (cell q).upper j + (margin : ℤ) ≤ T.upper j
  cell_pair : Pairwise fun p q => (cell p).SeparatedBy (cell q) (margin : ℤ)
  array_count : array.carriers.card ≤ arrayBound
  array_heights : ∀ p ∈ array.carriers, array.height p = top
  array_slots : array.OutputRoomSlots M machine width arrayGap
  port_width : ∀ p j, j ≠ ports.normal p → (aperture : ℤ) ≤ (ports.box p).upper j - (ports.box p).lower j
  port_pair : Pairwise fun p q => (ports.footprint p).SeparatedBy (ports.footprint q) guard
  active_clear : ∀ p q, q ∈ W.upperCapOwners →
    (ports.footprint p).SeparatedBy (projectedLatticeBox (W.physicalBox (Sum.elim id id q)) movie) space
  no_outlet_clear : ∀ p (q : ↥Y.owners), (Y.chart.collars q).count = 0 →
    (ports.footprint p).SeparatedBy (Y.chart.outer q.val) 0
  neighbor_clear : ∀ p q, q ∈ capLookaheadInventory I A B movie R.crossing true →
    (ports.footprint p).SeparatedBy (Y.guard q) (lookWidth : ℤ)
  normal_wall : ∀ p j, movie.succAbove j = ports.normal p →
    ((ports.footprint p).lower j = (projectedLatticeBox A movie).lower j ∨
      (pad : ℤ) ≤ (ports.footprint p).lower j - (projectedLatticeBox A movie).lower j) ∧
    ((ports.footprint p).upper j = (projectedLatticeBox A movie).upper j ∨
      (pad : ℤ) ≤ (projectedLatticeBox A movie).upper j - (ports.footprint p).upper j)
  stage : PositiveArrayStage (projectedLatticeBox A movie).finsetCells array (ArrayBoundary.empty P movie scale)
    ((W.wrappedPhysical ∩ extrudedRegion movie (A.upper movie - (top : ℤ)) top
      (projectedLatticeBox A movie).finsetCells) ∪ channels) (A.upper movie - (top : ℤ)) top
  transverse_guard : ∀ p j, movie.succAbove j ≠ ports.normal p →
    (projectedLatticeBox A movie).lower j + guard ≤ (ports.footprint p).lower j ∧
    (ports.footprint p).upper j + guard ≤ (projectedLatticeBox A movie).upper j
  normal_far : ∀ p j, movie.succAbove j = ports.normal p →
    (pad : ℤ) ≤ (ports.footprint p).upper j - (ports.footprint p).lower j ∧
    ((pad : ℤ) ≤ (ports.footprint p).lower j - (projectedLatticeBox A movie).lower j ∨
      (pad : ℤ) ≤ (projectedLatticeBox A movie).upper j - (ports.footprint p).upper j)

end ScheduledMovieRealization



end ContinuousRectangleTilings


