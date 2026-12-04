-- Prove2me | Definitions.hex_b4.hex_68.Def_RectangleTilingsCollectorResidualAssembly
-- name    : RectangleTilingsCollectorResidualAssembly
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:45:50.125157+00:00
-- url     : https://prove2.me/theorems/b468fb96-d949-5931-aba0-29a309dd987e
-- title:
--   RectangleTilingsCollectorResidualAssembly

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
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling

/-! Exact two-ended collector reserves and positive slab assembly. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

namespace LiteralMovieChronology

variable {start finish : ℤ} {M : ℕ+} (C : LiteralMovieChronology start finish M)









end LiteralMovieChronology

namespace StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4} {start finish : ℤ}
variable {ι β : Type*}

def continuingCollectorLanes (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (receive : ι → ℕ) (K : Finset β) (Y : β → StraightMovieBridge M movie) (emit : β → ℕ)
    (k : ℕ) : Finset (Site 3) :=
  (J.filter (fun p => k < receive p)).biUnion (fun p => (X p).outgoing.footprint.finsetCells) ∪
    (K.filter (fun p => emit p < k)).biUnion (fun p => (Y p).outgoing.footprint.finsetCells)

def activeCollectorClips (J : Finset ι) (X : ι → StraightMovieBridge M movie)
    (receive : ι → ℕ) (K : Finset β) (Y : β → StraightMovieBridge M movie) (emit : β → ℕ)
    (k : ℕ) : Finset (Site 4) :=
  (J.filter (fun p => k = receive p)).biUnion (fun p => (X p).incoming.movieCells) ∪
    (K.filter (fun p => k = emit p)).biUnion (fun p => (Y p).outgoing.movieCells)

def twoEndedCollectorReserve (C : LiteralMovieChronology start finish M) (physical : Finset (Site 3))
    (J : Finset ι) (X : ι → StraightMovieBridge M movie) (receive : ι → Fin C.count)
    (K : Finset β) (Y : β → StraightMovieBridge M movie) (emit : β → Fin C.count)
    (k : ℕ) : Finset (Site 4) :=
  extrudedRegion movie (C.cell k).lower (C.cell k).width
      (physical ∪ continuingCollectorLanes J X (fun p => (receive p).val) K Y (fun p => (emit p).val) k) ∪
    activeCollectorClips J X (fun p => (receive p).val) K Y (fun p => (emit p).val) k







end StraightMovieBridge

end ContinuousRectangleTilings


