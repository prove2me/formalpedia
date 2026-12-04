-- Prove2me | Definitions.hex_65.hex_1c.Def_RectangleTilingsBoundaryRecoderBridgePads
-- name    : RectangleTilingsBoundaryRecoderBridgePads
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:54:33.351724+00:00
-- url     : https://prove2.me/theorems/651c2364-214f-5f65-bef2-a616b64c9ec0
-- title:
--   RectangleTilingsBoundaryRecoderBridgePads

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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Definitions.hex_22.hex_a5.Def_RectangleTilingsBoundaryRecoderChronology
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The two periodic pads contain precisely the through lanes on their
own side of a boundary-retaining recoder. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace ContinuousRectangleTilings.StraightMovieBridge

open ProjectedArray
open scoped Classical

variable {M : ℕ+} {movie : Fin 4}

theorem mem_cells_iff_interval (X : StraightMovieBridge M movie) (u : Site 4) :
    u ∈ X.cells ↔
      X.outgoing.start ≤ u movie ∧ u movie < X.arrival + (X.arrivalWidth : ℤ) ∧
      movie.removeNth u ∈ X.outgoing.footprint.finsetCells := by
  rw [X.exactCells, mem_extrudedRegion]
  have he : X.outgoing.start + (((X.outgoing.width + X.gap) + X.arrivalWidth : ℕ) : ℤ) =
      X.arrival + (X.arrivalWidth : ℤ) := by
    rw [Nat.cast_add, Nat.cast_add, X.gap_cast]
    unfold cut
    ring
  rw [he]

variable {W : EventInterval} {pad terminalMax slotWidth : ℕ} {ι κ : Type}
  (D : BoundaryRecoderChronology M W pad terminalMax slotWidth)
  (J : Finset ι) (X : ι → StraightMovieBridge M movie)
  (K : Finset κ) (Y : κ → StraightMovieBridge M movie)



end ContinuousRectangleTilings.StraightMovieBridge


