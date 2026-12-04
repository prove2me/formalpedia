-- Prove2me | Theorems.hex_f8.hex_4d.Thm_ContinuousRectangleTilings_ActualDirectionalMoviePlan_Prepared_exists_positiveCapCatalogue_of_roster
-- name    : ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_positiveCapCatalogue_of_roster
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T13:28:13.596682+00:00
-- url     : https://prove2.me/theorems/f84d1adb-0913-57b4-bfd1-4bac9856cbad
-- title:
--   Compiling a spaced enclosure list into a positive cap
-- statement:
--   Given a prepared plan, an enclosure list with its prescribed spacing and count bounds, an emitting-owner flag, and the required positive widths, separation and neutral stock, there is a positive upper-cap catalogue with the plan's aperture and port bound. Every outlet avoids the outer enclosure of each nonemitting owner.
-- source:
--   Lean project Theorems/RectangleTilingsPreparedCapCatalogue.lean, lines 35–193. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, geometric directional filling (lines 194–204).

import Mathlib.Algebra.BigOperators.Associated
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
import Mathlib.Data.Finset.Max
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
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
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
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_39.hex_e2.Def_RectangleTilingsPreparedCapCatalogue
import Definitions.hex_0e.hex_28.Def_RectangleTilingsWideCapBudget
import Definitions.hex_38.hex_96.Def_RectangleTilingsStationaryColumnCollar
import Definitions.hex_01.hex_53.Def_RectangleTilingsSpacedPeriodicEnclosures
import Definitions.hex_5b.hex_e5.Def_RectangleTilingsSpacedCapCatalogueAssembly
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_b7.hex_83.Def_RectangleTilingsProjectedRodExterior
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_4c.hex_c4.Def_RectangleTilingsDirectionalFillerFromRealizedMovie
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_eb.hex_cc.Def_RectangleTilingsCapWideEarlyCutoff
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_3b.hex_5e.Def_RectangleTilingsArrayCharge
import Definitions.hex_9c.hex_a6.Def_RectangleTilingsActualMovieMachinePlan
import Definitions.hex_35.hex_83.Def_RectangleTilingsActualDirectionalStartup
import Definitions.hex_11.hex_27.Def_RectangleTilingsActualDirectionalPrepared
import Definitions.hex_11.hex_82.Def_RectangleTilingsActualDirectionalLatePlan
import Definitions.hex_f2.hex_42.Def_RectangleTilingsActualCapStartupScalars
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-! Run the count-first literal cap compiler on the actual spaced roster.
This keeps the true neutral stock separate until the positive cap is read back. -/

set_option autoImplicit false
set_option maxHeartbeats 18500000
set_option maxRecDepth 15000
noncomputable section

section
namespace ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
end ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared
open ContinuousRectangleTilings
open ContinuousRectangleTilings.ActualDirectionalMoviePlan
open ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared

open ProjectedArray ProjectedRodExterior StationaryColumnCollar ScheduledMovieRealization
open scoped Classical

variable {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
  {U : ActualDirectionalMovieStartup P M movie} {R : ActualDirectionalPlanRequests}
  {K B0 : ℕ} {L : ActualDirectionalMoviePlan U R K B0}
  {ι : Type} [DecidableEq ι] {A : HalfOpenLatticeBox 4} {I : Finset ι}
  {B : ι → HalfOpenLatticeBox 4} {kind : ι → DirectionalHoleKind movie} {top : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind U.floor.bottom top L.ScheduledLength
    (L.machine.schedule.gap K) K (L.machine.schedule.maxWidth K B0) (L.machine.schedule.expansion B0)
    U.early.oldSide U.early.oldCount}
  {W : ScheduledMovieRealization S} {phase : Site 3} {clearance size : ℕ}
  (V : L.Prepared W phase clearance size)

include V in
theorem ContinuousRectangleTilings.ActualDirectionalMoviePlan.Prepared.exists_positiveCapCatalogue_of_roster
    {owner : Type} (keys : Finset owner) (stock : owner → HalfOpenLatticeBox 3)
    (C : SpacedPeriodicEnclosureRoster keys (projectedLatticeBox A movie) stock
      (capFixedEnds (projectedLatticeBox A movie)) M L.wideCap.collarMargin L.wideCap.spacing
      (capWideLevelBound (capRosterCount (K := K) (M := M)) L.D.capArrays))
    (emitting : owner → Bool)
    (hCount : keys.card ≤ capRosterCount (K := K) (M := M) + L.D.capArrays)
    (hStock : ∀ p ∈ keys, ∀ j,
      ((max 1
        (capWideEarlyCutoff U.palette_twoAxis M U.palette_period U.cap_aperture_pos U.primitive_cap_outlet) : ℕ) : ℤ) ≤
        (stock p).upper j - (stock p).lower j)
    (hEmittingWall : ∀ p ∈ keys, emitting p = true → ∀ j,
      (U.cap.capPad : ℤ) ≤ (stock p).upper j - (stock p).lower j)
    (hThin : ∀ p ∈ keys, emitting p = true → ∀ j,
      (2 * max U.cap.capGuard U.cap.aperture : ℕ) + 2 * (U.cap.aperture : ℤ) + 2 * (M : ℤ) ≤
        (stock p).upper j - (stock p).lower j)
    (hFace : ∀ p ∈ keys, emitting p = true → ∀ j, ∃ b : Bool, (j, b) ∈ availableFaces (C.outer p) (stock p))
    (hNeutral : ∀ p ∈ keys, emitting p = false → ∃ i j : Fin 3, i ≠ j ∧
      (M : ℤ) ∣ (stock p).upper i - (stock p).lower i ∧
      (M : ℤ) ∣ (stock p).upper j - (stock p).lower j)
    (hSpan : ∀ p ∈ keys, NonspanningTwo (projectedLatticeBox A movie) (C.outer p))
    (hPair : (keys : Set owner).Pairwise fun p q => (C.outer p).SeparatedBy (C.outer q)
      ((max L.wideCap.pairGap L.cap.space : ℕ) : ℤ))
    (hCharge : finiteRegionCharge (periodPalette M) ((projectedLatticeBox A movie).finsetCells \
      keys.biUnion (fun p => (stock p).finsetCells)) = 0)
    (reserved : Finset (Site 3)) (hReserved : reserved ⊆ keys.biUnion fun p => (stock p).finsetCells)
    (hNeutralStock : FiniteRegionTiling P (extrudedRegion movie (A.upper movie - (top : ℤ)) top
      ((keys.biUnion fun p => (stock p).finsetCells) \ reserved))) :
    ∃ D : SpacedPeriodicEnclosureRoster.PositiveCapCatalogue (P := P) (M := M)
      (I := keys) (B := projectedLatticeBox A movie) (X := stock) movie (A.upper movie - (top : ℤ)) top
      U.cap.aperture U.cap.capPad L.far L.wideCap.pairGap U.cap.capGuard (max L.cap.space L.lookReach) L.D.capPorts reserved,
      ∀ p r, r ∈ keys → emitting r = false → (D.ports.footprint p).SeparatedBy (C.outer r) 0 := by sorry
