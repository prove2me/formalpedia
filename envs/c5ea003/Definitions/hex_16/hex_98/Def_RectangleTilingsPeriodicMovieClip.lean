-- Prove2me | Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
-- name    : RectangleTilingsPeriodicMovieClip
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:41:17.614641+00:00
-- url     : https://prove2.me/theorems/16983620-0a9d-582b-adf2-bb886646fd46
-- title:
--   RectangleTilingsPeriodicMovieClip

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
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_91.hex_80.Def_RectangleTilingsTransverseStreamParking
import Definitions.hex_79.hex_b5.Def_RectangleTilingsRecodingFaceCharge
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Read the exact normal intervals of movie clips into the phase processor. -/

set_option autoImplicit false
set_option maxHeartbeats 2250000
noncomputable section

namespace ContinuousRectangleTilings

/-- A straight clip with a literal period-divisible interval in a
non-movie direction. Movie height and position can vary freely. -/
structure PeriodicMovieClip (M : ℕ+) (movie : Fin 4) where
  footprint : HalfOpenLatticeBox 3
  normal : Fin 3
  ordered : ∀ j, footprint.lower j ≤ footprint.upper j
  periodic : (M : ℤ) ∣ footprint.upper normal - footprint.lower normal
  start : ℤ
  width : ℕ

namespace PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

def box (C : PeriodicMovieClip M movie) : HalfOpenLatticeBox 4 :=
  extrudedBox movie C.start C.width C.footprint

def axis (C : PeriodicMovieClip M movie) : Fin 4 := movie.succAbove C.normal

def normalStart (C : PeriodicMovieClip M movie) : ℤ := C.footprint.lower C.normal

def normalLength (C : PeriodicMovieClip M movie) : ℕ :=
  (C.footprint.upper C.normal - C.normalStart).toNat

def crossSection (C : PeriodicMovieClip M movie) : Finset (Site 3) :=
  (projectedLatticeBox C.box C.axis).finsetCells

theorem normalLength_cast (C : PeriodicMovieClip M movie) :
    (C.normalLength : ℤ) = C.footprint.upper C.normal - C.normalStart :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (C.ordered C.normal))



theorem normalReadback (C : PeriodicMovieClip M movie) :
    extrudedRegion C.axis C.normalStart C.normalLength C.crossSection =
      extrudedRegion movie C.start C.width C.footprint.finsetCells := by
  rw [crossSection, extrudedRegion_box, extrudedRegion_box]
  apply congrArg HalfOpenLatticeBox.finsetCells
  change extrudedBox C.axis C.normalStart C.normalLength (projectedLatticeBox C.box C.axis) = C.box
  apply extrudedBox_projected_eq_of_normal_endpoints
  · simp only [box, axis, normalStart, extrudedBox_transverse_lower]
  · rw [C.normalLength_cast]
    simp only [box, axis, normalStart, extrudedBox_transverse_upper, add_sub_cancel]



end PeriodicMovieClip
end ContinuousRectangleTilings


