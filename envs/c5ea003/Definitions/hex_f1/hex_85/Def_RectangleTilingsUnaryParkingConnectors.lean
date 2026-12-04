-- Prove2me | Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
-- name    : RectangleTilingsUnaryParkingConnectors
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:54:14.734264+00:00
-- url     : https://prove2.me/theorems/f1858806-cb16-53c5-b1cb-6fed460f4e8a
-- title:
--   RectangleTilingsUnaryParkingConnectors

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
import Mathlib.Algebra.MonoidAlgebra.Lift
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
import Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Connect every original event port to its own unary parking slot
and then to its actual parked arrival. Each connection keeps its
original normal support and is positively tiled. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
noncomputable section

namespace ContinuousRectangleTilings.FixedRunParking

open scoped Classical

variable {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
  {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}

structure UnaryParkingConnectors
    (R : FixedRunParking M movie ambient I source J obstacle gap margin)
    (C : LiteralMovieChronology start finish M) (hCount : C.count = I.card)
    (arrival : ℤ) (minWidth : ℕ) where
  before : ↥I → ℕ
  after : ↥I → ℕ
  finalWidth : ↥I → ℕ
  widths : ∀ p, minWidth ≤ before p ∧ before p < minWidth + (M : ℕ) ∧
    minWidth ≤ after p ∧ after p < minWidth + (M : ℕ) ∧
    minWidth ≤ finalWidth p ∧ finalWidth p < minWidth + (M : ℕ)
  slotWidth : ∀ p, before p + after p ≤ (C.cell (unaryOrder I p.val)).width
  pairPeriod : ∀ p, (M : ℕ) ∣ before p + after p
  X : ↥I → StraightMovieBridge M movie
  Y : ↥I → StraightMovieBridge M movie
  sourceExact : ∀ p, (X p).outgoing = source p.val
  arrivalExact : ∀ p, (X p).incoming = (source p.val).atFace (C.cell (unaryOrder I p.val)).lower (before p)
  departingExact : ∀ p, (Y p).outgoing = (R.parked p.val).atFace
    ((C.cell (unaryOrder I p.val)).lower + ((C.cell (unaryOrder I p.val)).width : ℤ) - (after p : ℤ)) (after p)
  parkedExact : ∀ p, (Y p).incoming = (R.parked p.val).atFace arrival (finalWidth p)
  afterCut : ∀ p, (Y p).cut = (C.cell (unaryOrder I p.val)).upper
  beforeCut : ∀ p, (X p).cut ≤ start
  finalCut : ∀ p, finish ≤ (Y p).arrival
  Xpositive : ∀ p, FiniteRegionTiling P (X p).cells
  Ypositive : ∀ p, FiniteRegionTiling P (Y p).cells



end ContinuousRectangleTilings.FixedRunParking


