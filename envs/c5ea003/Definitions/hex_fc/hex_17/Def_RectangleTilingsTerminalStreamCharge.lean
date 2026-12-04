-- Prove2me | Definitions.hex_fc.hex_17.Def_RectangleTilingsTerminalStreamCharge
-- name    : RectangleTilingsTerminalStreamCharge
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T08:45:54.728327+00:00
-- url     : https://prove2.me/theorems/fc179397-eb68-5e27-b1fb-22ca32530674
-- title:
--   RectangleTilingsTerminalStreamCharge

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
import Definitions.hex_7f.hex_36.Def_RectangleTilingsCommonTransportBlocks
import Definitions.hex_d0.hex_52.Def_RectangleTilingsStageJoins
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_2f.hex_42.Def_RectangleTilingsStreamBalance
import Definitions.hex_09.hex_cb.Def_RectangleTilingsScheduledStreamPhase
import Definitions.hex_d8.hex_ee.Def_RectangleTilingsArrayWordCatalogue
import Definitions.hex_82.hex_de.Def_RectangleTilingsSpanningDirectionalFiller
import Definitions.hex_01.hex_07.Def_RectangleTilingsPositiveFootprintPlacement
import Definitions.hex_7b.hex_e0.Def_RectangleTilingsArrayBoundaryJoins
import Definitions.hex_a8.hex_c0.Def_RectangleTilingsPlacedArrayCharge
import Definitions.hex_3c.hex_37.Def_RectangleTilingsLiteralArrayStages
import Definitions.hex_1f.hex_be.Def_RectangleTilingsReflectedOuterCap
import Definitions.hex_09.hex_66.Def_RectangleTilingsLiteralMovieAssembly
import Definitions.hex_c9.hex_3a.Def_RectangleTilingsStreamBridgeReadback
import Definitions.hex_cf.hex_16.Def_RectangleTilingsCollectorPhaseChronology
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! The original source charge transfers to the terminal clips through
periodic waiting and complementary recoding pairs. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace ContinuousRectangleTilings

open scoped BigOperators

namespace PeriodicMovieClip

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem periodic_extrusion_charge_zero (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (X : PeriodicMovieClip M movie)
    (start : ℤ) (height : ℕ) (hh : (M : ℕ) ∣ height) :
    finiteRegionCharge P (extrudedRegion movie start height X.footprint.finsetCells) = 0 := by
  have hs (R : Box 3) (hR : R ∈ deleteAxisPalette P movie) (j : Fin 3) :
      (R j : ℕ) ∣ (M : ℕ) := by
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hR
    exact hM T hT (movie.succAbove j)
  have hq := (hP.deleteAxisPalette movie).finiteRegionCharge_periodicSide_three
    M hs X.footprint X.ordered X.normal X.periodic
  exact finiteRegionCharge_extruded_zero_of_projected_zero P movie start height
    (fun R hR => (hM R hR movie).trans hh) _ hq

end PeriodicMovieClip

namespace StraightMovieBridge

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}

theorem endpoint_charges_zero (hP : TwoAxisCondition P)
    (hM : ∀ R ∈ P, ∀ j, (R j : ℕ) ∣ (M : ℕ)) (X : StraightMovieBridge M movie) :
    finiteRegionCharge P X.outgoing.movieCells + finiteRegionCharge P X.incoming.movieCells = 0 := by
  let F := X.outgoing.footprint.finsetCells
  let a := X.outgoing.start
  let w := X.outgoing.width
  let n := X.gap
  let b := X.arrivalWidth
  have hCut : a + ((w + n : ℕ) : ℤ) = X.arrival := by
    rw [Nat.cast_add, X.gap_cast, ← add_assoc]
    change X.cut + (X.arrival - X.cut) = X.arrival
    ring
  have hOuter := (extrudedRegion_append movie F a w n)
  have hInner := (extrudedRegion_append movie F a (w + n) b)
  rw [hCut, ← hOuter.2] at hInner
  have hd₁ : Disjoint X.outgoing.movieCells X.middle := hOuter.1
  have hd₂ : Disjoint (X.outgoing.movieCells ∪ X.middle) X.incoming.movieCells := hInner.1
  have hPeriod : (M : ℕ) ∣ (w + n) + b := by
    rw [show w + n + b = (w + b) + n by omega]
    exact dvd_add X.widths X.gap_dvd
  have hAll := X.outgoing.periodic_extrusion_charge_zero hP hM a ((w + n) + b) hPeriod
  rw [← X.exactCells] at hAll
  change finiteRegionCharge P ((X.outgoing.movieCells ∪ X.middle) ∪ X.incoming.movieCells) = 0 at hAll
  have hGap : finiteRegionCharge P X.middle = 0 :=
    X.outgoing.periodic_extrusion_charge_zero hP hM X.cut n X.gap_dvd
  rwa [finiteRegionCharge_union _ _ _ hd₂, finiteRegionCharge_union _ _ _ hd₁, hGap, add_zero] at hAll

end StraightMovieBridge





end ContinuousRectangleTilings


