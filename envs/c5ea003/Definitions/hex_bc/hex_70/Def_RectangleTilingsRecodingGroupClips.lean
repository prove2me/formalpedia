-- Prove2me | Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
-- name    : RectangleTilingsRecodingGroupClips
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:42:36.657486+00:00
-- url     : https://prove2.me/theorems/bc70686b-b880-553b-987d-226819c3e18d
-- title:
--   RectangleTilingsRecodingGroupClips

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
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover

/-! The two temporary ends of each recoding group on their actual normal supports. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
noncomputable section

namespace ContinuousRectangleTilings.PeriodicMovieClip

variable {M : ℕ+} {movie : Fin 4}

def atFace (C : PeriodicMovieClip M movie) (start : ℤ) (width : ℕ) : PeriodicMovieClip M movie :=
  { C with start, width }

def translateFootprint (C : PeriodicMovieClip M movie) (shift : Site 3) : PeriodicMovieClip M movie where
  footprint := C.footprint.translate shift
  normal := C.normal
  start := C.start
  width := C.width
  ordered := fun j => add_le_add_right (C.ordered j) _
  periodic := by
    change (M : ℤ) ∣ shift C.normal + C.footprint.upper C.normal - (shift C.normal + C.footprint.lower C.normal)
    convert C.periodic using 1
    ring

theorem translateFootprint_normalStart (C : PeriodicMovieClip M movie) (shift : Site 3)
    (hShift : shift C.normal = 0) : (C.translateFootprint shift).normalStart = C.normalStart := by
  change shift C.normal + C.footprint.lower C.normal = C.footprint.lower C.normal
  rw [hShift, zero_add]

theorem translateFootprint_normalLength (C : PeriodicMovieClip M movie) (shift : Site 3) :
    (C.translateFootprint shift).normalLength = C.normalLength := by
  change (shift C.normal + C.footprint.upper C.normal - (shift C.normal + C.footprint.lower C.normal)).toNat =
    (C.footprint.upper C.normal - C.footprint.lower C.normal).toNat
  congr 1
  ring



def movieCells (C : PeriodicMovieClip M movie) : Finset (Site 4) :=
  extrudedRegion movie C.start C.width C.footprint.finsetCells





end ContinuousRectangleTilings.PeriodicMovieClip


