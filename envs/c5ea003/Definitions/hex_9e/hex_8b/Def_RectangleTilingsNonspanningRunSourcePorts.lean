-- Prove2me | Definitions.hex_9e.hex_8b.Def_RectangleTilingsNonspanningRunSourcePorts
-- name    : RectangleTilingsNonspanningRunSourcePorts
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:55:16.520846+00:00
-- url     : https://prove2.me/theorems/9e8b27dd-54eb-5654-a76d-9a0ed1bc05cf
-- title:
--   RectangleTilingsNonspanningRunSourcePorts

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
import Definitions.hex_97.hex_0a.Def_RectangleTilingsProtectedRunSource
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_a1.hex_35.Def_RectangleTilingsActualRunSourcePorts
import Definitions.hex_10.hex_e5.Def_RectangleTilingsNonspanningOrientedRunPackets
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_a1.hex_27.Def_RectangleTilingsScheduledRunReserves
import Definitions.hex_1f.hex_23.Def_RectangleTilingsScheduledRunFootprint
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_fb.hex_93.Def_RectangleTilingsDirectionalRunWindows

set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace ContinuousRectangleTilings.NonspanningOrientedRunPacket

open ProjectedArray

variable {P : Finset (Box 4)} {A B : HalfOpenLatticeBox 4} {movie normal : Fin 4}
  {M : ℕ+} {bottom top expansion a K : ℕ} {band : EventInterval} {forward : Bool}
  {buffer gap guard sideBound groupBound : ℕ}
  (R : NonspanningOrientedRunPacket P A B movie normal M bottom top expansion a K band
    forward buffer gap guard sideBound groupBound)

theorem port_positive (ha : 0 < a) (p : Fin R.count) (j : Fin 4) :
    (R.port p).lower j < (R.port p).upper j := by
  by_cases hj : j = normal
  · subst j; exact (R.normal_positive_periodic p).1
  · exact sub_pos.mp ((Int.natCast_pos.mpr ha).trans_le (R.port_minimum p j hj))



/-- All short source dimensions use the actual uniform export bound,
independently of the later scheduled wrapper width. -/
def sourcePorts (ha : 0 < a) (hn : normal ≠ movie)
    (hAllowed : if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) :
    LiteralMoviePorts M movie (if forward then band.upper else band.lower)
      sideBound K forward R.toScheduledRunPortPacket.ports where
  count := R.count
  count_le := R.count_le
  box := R.port
  normal := fun _ => normal
  normal_ne := fun _ => hn
  normal_pos := fun p => (R.normal_positive_periodic p).1
  periodic := fun p => (R.normal_positive_periodic p).2
  transverse := fun p j hj => ⟨sub_pos.mpr (R.port_positive ha p j), R.side_bound p j hj⟩
  on_face := by
    intro p
    have h := R.facing p
    cases forward
    · change B.lower movie ≠ A.lower movie at hAllowed
      have hw := R.geometry.movie_window.1
      rw [directionalRunWindowLower, if_neg hAllowed] at hw
      exact h.trans hw
    · change B.upper movie ≠ A.upper movie at hAllowed
      have hw := R.geometry.movie_window.2
      rw [directionalRunWindowUpper, if_neg hAllowed] at hw
      exact h.trans hw
  disjoint := R.port_disjoint
  cover := rfl



/-- Reuse the checked protected batch, phase-margin, and support-group
export machinery without changing a count, source box, or reserve. -/
def toProtectedRunSource (ha : 0 < a) (hn : normal ≠ movie)
    (hAllowed : if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) :
    ProtectedRunSource P A B movie normal M bottom top expansion a K buffer band forward where
  packet := R.toScheduledRunPortPacket
  normal_periodic := R.normal_positive_periodic
  on_face := (R.sourcePorts ha hn hAllowed).on_face
  far_port_end := R.normal_buffer
  boundary_ports := R.normal_ends

@[simp] theorem toProtectedRunSource_packet (ha : 0 < a) (hn : normal ≠ movie)
    (hAllowed : if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie) :
    (R.toProtectedRunSource ha hn hAllowed).packet = R.toScheduledRunPortPacket := rfl

variable (ha : 0 < a) (hn : normal ≠ movie)
  (hAllowed : if forward then B.upper movie ≠ A.upper movie else B.lower movie ≠ A.lower movie)









end ContinuousRectangleTilings.NonspanningOrientedRunPacket


