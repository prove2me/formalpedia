-- Prove2me | Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
-- name    : RectangleTilingsLiteralMovieClipReadback
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:43:37.341866+00:00
-- url     : https://prove2.me/theorems/4bbf45aa-f255-55a4-8b35-56c0afd67ccc
-- title:
--   RectangleTilingsLiteralMovieClipReadback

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
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints

/-! The normal and movie descriptions of literal outgoing ports coincide. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts

variable {M : ℕ+} {movie : Fin 4} {face : ℤ}
variable {upper bound : ℕ} {forward : Bool} {U : Finset (Site 4)}

def movieWidth (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) : ℕ :=
  ((S.box p).upper movie - (S.box p).lower movie).toNat

theorem movieWidth_cast (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (S.movieWidth p : ℤ) = (S.box p).upper movie - (S.box p).lower movie :=
  Int.toNat_of_nonneg (S.transverse p movie (S.normal_ne p).symm).1.le



def clipNormal (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) : Fin 3 :=
  (Fin.exists_succAbove_eq (S.normal_ne p)).choose

theorem clipNormal_eq (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    movie.succAbove (S.clipNormal p) = S.normal p :=
  (Fin.exists_succAbove_eq (S.normal_ne p)).choose_spec

def asPeriodicMovieClip (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    PeriodicMovieClip M movie where
  footprint := S.footprint p
  normal := S.clipNormal p
  ordered := by
    intro j
    change (S.box p).lower (movie.succAbove j) ≤ (S.box p).upper (movie.succAbove j)
    by_cases h : movie.succAbove j = S.normal p
    · rw [h]
      exact (S.normal_pos p).le
    · exact sub_nonneg.mp (S.transverse p _ h).1.le
  periodic := by
    change (M : ℤ) ∣ (S.box p).upper (movie.succAbove (S.clipNormal p)) -
      (S.box p).lower (movie.succAbove (S.clipNormal p))
    rw [S.clipNormal_eq p]
    exact S.periodic p
  start := (S.box p).lower movie
  width := S.movieWidth p

theorem asPeriodicMovieClip_box (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (S.asPeriodicMovieClip p).box = S.box p := by
  apply extrudedBox_projected_eq_of_normal_endpoints
  · rfl
  · change (S.box p).upper movie = (S.box p).lower movie + (S.movieWidth p : ℤ)
    rw [S.movieWidth_cast]
    ring

theorem asPeriodicMovieClip_cells (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (S.asPeriodicMovieClip p).movieCells = (S.box p).finsetCells := by
  rw [PeriodicMovieClip.movieCells, extrudedRegion_box]
  exact congrArg HalfOpenLatticeBox.finsetCells (S.asPeriodicMovieClip_box p)

theorem asPeriodicMovieClip_endpoints (S : LiteralMoviePorts M movie face upper bound forward U) (p : Fin S.count) :
    (S.asPeriodicMovieClip p).start = if forward then face - (S.movieWidth p : ℤ) else face := by
  have h := S.on_face p
  cases forward
  · exact h
  · simp only [if_true] at h ⊢
    change (S.box p).lower movie = face - (S.movieWidth p : ℤ)
    rw [S.movieWidth_cast p]
    omega



end ContinuousRectangleTilings.ProjectedArray.LiteralMoviePorts


