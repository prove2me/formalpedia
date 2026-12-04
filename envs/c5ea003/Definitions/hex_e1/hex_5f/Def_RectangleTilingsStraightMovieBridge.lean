-- Prove2me | Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
-- name    : RectangleTilingsStraightMovieBridge
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:44:33.512712+00:00
-- url     : https://prove2.me/theorems/e15f2a5e-13c1-55a6-8dd1-353532aac61f
-- title:
--   RectangleTilingsStraightMovieBridge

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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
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
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_ed.hex_4d.Def_RectangleTilingsTwoAxisBands
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_91.hex_80.Def_RectangleTilingsTransverseStreamParking
import Definitions.hex_0d.hex_3b.Def_RectangleTilingsReflections
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift

/-! One actual continuously reserved stream span between two exposed ports. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section

namespace ContinuousRectangleTilings

structure StraightMovieBridge (M : ℕ+) (movie : Fin 4) where
  outgoing : PeriodicMovieClip M movie
  arrival : ℤ
  arrivalWidth : ℕ
  ordered : outgoing.start + (outgoing.width : ℤ) ≤ arrival
  phase : outgoing.start + (outgoing.width : ℤ) ≡ arrival [ZMOD (M : ℤ)]
  widths : (M : ℕ) ∣ outgoing.width + arrivalWidth

namespace StraightMovieBridge

variable {M : ℕ+} {movie : Fin 4}

def cut (X : StraightMovieBridge M movie) : ℤ := X.outgoing.start + (X.outgoing.width : ℤ)

def gap (X : StraightMovieBridge M movie) : ℕ := (X.arrival - X.cut).toNat

def incoming (X : StraightMovieBridge M movie) : PeriodicMovieClip M movie :=
  X.outgoing.atFace X.arrival X.arrivalWidth

def middle (X : StraightMovieBridge M movie) : Finset (Site 4) :=
  extrudedRegion movie X.cut X.gap X.outgoing.footprint.finsetCells

def cells (X : StraightMovieBridge M movie) : Finset (Site 4) :=
  (X.outgoing.movieCells ∪ X.middle) ∪ X.incoming.movieCells

theorem gap_cast (X : StraightMovieBridge M movie) : (X.gap : ℤ) = X.arrival - X.cut :=
  Int.toNat_of_nonneg (sub_nonneg.mpr X.ordered)

theorem gap_dvd (X : StraightMovieBridge M movie) : (M : ℕ) ∣ X.gap := by
  apply Int.natCast_dvd_natCast.mp
  rw [X.gap_cast]
  exact Int.modEq_iff_dvd.mp X.phase

theorem exactCells (X : StraightMovieBridge M movie) :
    X.cells = extrudedRegion movie X.outgoing.start
      ((X.outgoing.width + X.gap) + X.arrivalWidth) X.outgoing.footprint.finsetCells := by
  have h1 := (extrudedRegion_append movie X.outgoing.footprint.finsetCells X.outgoing.start
    X.outgoing.width X.gap).2
  have h2 := (extrudedRegion_append movie X.outgoing.footprint.finsetCells X.outgoing.start
    (X.outgoing.width + X.gap) X.arrivalWidth).2
  have hCut : X.outgoing.start + ((X.outgoing.width + X.gap : ℕ) : ℤ) = X.arrival := by
    rw [Nat.cast_add, X.gap_cast, ← add_assoc]
    change X.cut + (X.arrival - X.cut) = X.arrival
    ring
  rw [hCut, ← h1] at h2
  exact h2



/-- A stream bridge is confined to the indicated literal base lane. -/
theorem disjoint_of_lane_disjoint (A B : StraightMovieBridge M movie)
    (hApart : Disjoint A.outgoing.footprint.finsetCells B.outgoing.footprint.finsetCells) :
    Disjoint A.cells B.cells := by
  rw [A.exactCells, B.exactCells]
  apply Finset.disjoint_left.mpr
  intro u ha hb
  exact Finset.disjoint_left.mp hApart ((mem_extrudedRegion _ _ _ _ _).mp ha).2.2
    ((mem_extrudedRegion _ _ _ _ _).mp hb).2.2


/-- Reverse the stream toward an earlier movie face while preserving
both literal end windows and the entire positive middle. -/
def reflect (X : StraightMovieBridge M movie) (center : ℤ) : StraightMovieBridge M movie where
  outgoing := X.outgoing.atFace (center - (X.arrival + (X.arrivalWidth : ℤ))) X.arrivalWidth
  arrival := center - X.cut
  arrivalWidth := X.outgoing.width
  ordered := by
    change center - (X.arrival + (X.arrivalWidth : ℤ)) + (X.arrivalWidth : ℤ) ≤ center - X.cut
    have h := X.ordered
    change X.cut ≤ X.arrival at h
    omega
  phase := by
    change center - (X.arrival + (X.arrivalWidth : ℤ)) + (X.arrivalWidth : ℤ) ≡ center - X.cut [ZMOD (M : ℤ)]
    rw [show center - (X.arrival + (X.arrivalWidth : ℤ)) + (X.arrivalWidth : ℤ) = center - X.arrival by ring]
    exact (Int.ModEq.refl center).sub X.phase.symm
  widths := by
    change (M : ℕ) ∣ X.arrivalWidth + X.outgoing.width
    rw [add_comm]
    exact X.widths

theorem reflect_gap (X : StraightMovieBridge M movie) (center : ℤ) :
    (X.reflect center).gap = X.gap := by
  apply Int.ofNat_inj.mp
  rw [StraightMovieBridge.gap_cast, X.gap_cast]
  change center - X.cut - (center - (X.arrival + (X.arrivalWidth : ℤ)) + (X.arrivalWidth : ℤ)) =
    X.arrival - X.cut
  ring

theorem reflect_cells (X : StraightMovieBridge M movie) (center : ℤ) :
    (X.reflect center).cells = reflectRegion movie center X.cells := by
  rw [StraightMovieBridge.exactCells, X.exactCells, reflectRegion_movie_extruded, X.reflect_gap]
  have hWidth : X.arrivalWidth + X.gap + X.outgoing.width = X.outgoing.width + X.gap + X.arrivalWidth := by omega
  change extrudedRegion movie (center - (X.arrival + (X.arrivalWidth : ℤ)))
    (X.arrivalWidth + X.gap + X.outgoing.width) X.outgoing.footprint.finsetCells =
    extrudedRegion movie (center - (X.outgoing.start + ((X.outgoing.width + X.gap + X.arrivalWidth : ℕ) : ℤ)))
      (X.outgoing.width + X.gap + X.arrivalWidth) X.outgoing.footprint.finsetCells
  rw [hWidth]
  congr 1
  have h := X.gap_cast
  change (X.gap : ℤ) = X.arrival - (X.outgoing.start + (X.outgoing.width : ℤ)) at h
  push_cast
  omega

end StraightMovieBridge
end ContinuousRectangleTilings


