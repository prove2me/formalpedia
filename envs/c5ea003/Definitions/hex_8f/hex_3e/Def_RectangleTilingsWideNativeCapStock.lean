-- Prove2me | Definitions.hex_8f.hex_3e.Def_RectangleTilingsWideNativeCapStock
-- name    : RectangleTilingsWideNativeCapStock
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:57:16.085491+00:00
-- url     : https://prove2.me/theorems/8f3ed1bc-6ed4-58d9-af41-eb4ccea9829f
-- title:
--   RectangleTilingsWideNativeCapStock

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
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_b7.hex_ff.Def_RectangleTilingsRealizedPhysicalGeometry
import Definitions.hex_bf.hex_23.Def_RectangleTilingsCapNeutralNormalClamp
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ab.hex_ca.Def_RectangleTilingsScheduledCapInputs
import Definitions.hex_dc.hex_5d.Def_RectangleTilingsActualEventGuardInventory
import Definitions.hex_72.hex_71.Def_RectangleTilingsDirectionalStationarySlab
import Definitions.hex_fb.hex_02.Def_RectangleTilingsActualCapLookaheadGeometry

/-! The wide roof reserves the original active columns and the complete
lookahead of absent owners. Regular lookahead prisms are neutral, and an
absent run can use its actual periodic wrapper before late expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

noncomputable section

namespace ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead

open ProjectedArray
open scoped Classical

variable {ι : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {T : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  (Y : UpperCapLookahead X T regularGuard lookWidth lookReach)

abbrev wideActive (_Y : UpperCapLookahead X T regularGuard lookWidth lookReach) := physicalCapInventory I A B movie true

abbrev wideCross (_Y : UpperCapLookahead X T regularGuard lookWidth lookReach) :=
  capLookaheadInventory I A B movie T.crossing true

def wideNativeKeys := Y.wideActive ∪ Y.wideCross

def wideNativeEmits (p : ι) : Bool := decide (p ∈ Y.wideActive ∧ (kind p).isBaseRun = false)

def wideNativeBase (p : ι) : HalfOpenLatticeBox 3 :=
  if p ∈ Y.wideCross ∧ (kind p).isBaseRun = false then Y.outer p else projectedLatticeBox (W.physicalBox p) movie

def wideNativeInner (reach : ℕ) (p : ι) : HalfOpenLatticeBox 3 :=
  match kind p with
  | .baseRun _ hj => (projectedLatticeBox A movie).capNeutralNormalClamp (Y.wideNativeBase p)
      (Classical.choose (Fin.exists_succAbove_eq hj)) reach
  | _ => Y.wideNativeBase p

theorem wideNativeKeys_subset : Y.wideNativeKeys ⊆ I := by
  intro p hp
  rcases Finset.mem_union.mp hp with ha | hc
  · exact ((mem_physicalCapInventory I A B movie true p).mp ha).1
  · exact ((mem_physicalMovieBandInventory I B movie T.crossing p).mp
      ((@Finset.mem_sdiff ι (Classical.decEq ι) _ _ _).mp hc).1).1































def wideOwnerMap (_Y : UpperCapLookahead X T regularGuard lookWidth lookReach) : (ι ⊕ ι) ⊕ ι → ι :=
  Sum.elim (Sum.elim id id) id







def wideNativeRemoved (p : ι) : Finset (Site 3) :=
  if p ∈ Y.wideActive then (projectedLatticeBox (W.physicalBox p) movie).finsetCells else ∅







end ContinuousRectangleTilings.ScheduledMovieRealization.UpperCapLookahead


