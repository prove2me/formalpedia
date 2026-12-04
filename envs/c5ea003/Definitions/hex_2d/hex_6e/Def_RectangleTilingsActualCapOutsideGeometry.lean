-- Prove2me | Definitions.hex_2d.hex_6e.Def_RectangleTilingsActualCapOutsideGeometry
-- name    : RectangleTilingsActualCapOutsideGeometry
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T13:19:03.090604+00:00
-- url     : https://prove2.me/theorems/2d6ee0bb-e9c3-575a-b82e-5edc47fae982
-- title:
--   RectangleTilingsActualCapOutsideGeometry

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
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Polynomial.Basic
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
import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Congruence.Basic
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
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
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_5b.hex_2d.Def_RectangleTilingsAuxiliaryNormalWallSplit
import Definitions.hex_10.hex_14.Def_RectangleTilingsUnaryParkingAssembly
import Definitions.hex_88.hex_b1.Def_RectangleTilingsCausalOutsideParkedGeometry
import Definitions.hex_ad.hex_2a.Def_RectangleTilingsUpperCapParkingReadback
import Definitions.hex_37.hex_e7.Def_RectangleTilingsUpperCapRecodingWindow
import Definitions.hex_42.hex_26.Def_RectangleTilingsUniformRealizedUpperCap
import Definitions.hex_fa.hex_a2.Def_RectangleTilingsUnaryParkingOrder
import Definitions.hex_f1.hex_85.Def_RectangleTilingsUnaryParkingConnectors
import Definitions.hex_e1.hex_5f.Def_RectangleTilingsStraightMovieBridge
import Definitions.hex_02.hex_e6.Def_RectangleTilingsScheduledMovieRealization
import Definitions.hex_27.hex_19.Def_RectangleTilingsScheduledDirectionalMovie
import Definitions.hex_bc.hex_70.Def_RectangleTilingsRecodingGroupClips
import Definitions.hex_e3.hex_23.Def_RectangleTilingsRealizedUpperCapMachine
import Definitions.hex_61.hex_5b.Def_RectangleTilingsRealizedUpperCapLookahead
import Definitions.hex_16.hex_98.Def_RectangleTilingsPeriodicMovieClip
import Definitions.hex_8c.hex_42.Def_RectangleTilingsLiteralMovieChronology
import Definitions.hex_95.hex_c3.Def_RectangleTilingsFixedRunParkingReadiness
import Definitions.hex_3b.hex_07.Def_RectangleTilingsEventClustering
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_c8.Def_RectangleTilingsStationaryUnaryRod
import Definitions.hex_8a.hex_51.Def_RectangleTilingsScheduledUnaryParking
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_85.hex_b0.Def_RectangleTilingsLiteralMoviePorts
import Definitions.hex_75.hex_42.Def_RectangleTilingsLiteralMoviePortFootprints
import Definitions.hex_4b.hex_bf.Def_RectangleTilingsLiteralMovieClipReadback
import Definitions.hex_d3.hex_5e.Def_RectangleTilingsCausalOutsideCollectorCatalogue

/-! The literal cap outlets carry the collector geometry to the actual
retimed clips in their fixed parking addresses. -/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open ProjectedArray
open scoped Classical

namespace ScheduledMovieRealization.UpperCapMachineOutput

variable {ι κ : Type} [DecidableEq ι] {P : Finset (Box 4)} {A : HalfOpenLatticeBox 4}
  {I : Finset ι} {B : ι → HalfOpenLatticeBox 4} {movie : Fin 4} {M : ℕ+}
  {kind : ι → DirectionalHoleKind movie} {bottom top length gap countBound maxWidth expansion a K : ℕ}
  {S : ScheduledDirectionalMovie P A I B movie M kind bottom top length gap countBound maxWidth expansion a K}
  {W : ScheduledMovieRealization S} {pad coarse capWidth : ℕ} {radius space : ℤ}
  {X : UpperCapCollars W pad coarse capWidth radius space} {T : UpperCapRecodingWindow S}
  {regularGuard : ι → HalfOpenLatticeBox 3} {lookWidth lookReach : ℕ}
  {Y : UpperCapLookahead X T regularGuard lookWidth lookReach}
  {scale aperture arrayBound portBound : ℕ} {guard : ℤ}
  {O : κ → HalfOpenLatticeBox 3} {obstacles : Finset κ}
  {rows cols width depth side margin arrayGap machineGap n : ℕ}
  {row : Fin n → Fin rows} {col : Fin n → Fin cols}
  (Z : UpperCapMachineOutput Y scale aperture arrayBound portBound guard
    O obstacles rows cols width depth side margin arrayGap machineGap n row col)

theorem actualCapOutletGeometry
    {cutoff minimum phasePad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (hPos : 0 < pad) (hRod : rodMinimum ≤ aperture) (hShort : max cutoff minimum ≤ aperture)
    (hRaw : aperture + (M : ℕ) ≤ rawBound)
    (hPad : max (max rodMinimum rodClearance) (max cutoff (phasePad + (M : ℕ))) ≤ pad)
    (hGuard : (rodClearance : ℤ) ≤ guard) (hWidth : exteriorMinimum ≤ pad)
    (hFar : ∀ p, let c := Z.ports.orientedParkingClip p
      (sourceGuard : ℤ) ≤ c.footprint.lower c.normal - (projectedLatticeBox A movie).lower c.normal ∨
      (sourceGuard : ℤ) ≤ (projectedLatticeBox A movie).upper c.normal - c.footprint.upper c.normal) :
    ∀ p, OutsidePortGeometry (projectedLatticeBox A movie) (Z.ports.orientedParkingClip p)
      cutoff minimum phasePad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
  have hRodPad := ((le_max_left _ _).trans (le_max_left _ _)).trans hPad
  have hRodWall := ((le_max_right _ _).trans (le_max_left _ _)).trans hPad
  have hContactPad := ((le_max_right _ _).trans (le_max_right _ _)).trans hPad
  have hGuard0 : (0 : ℤ) ≤ guard := (Int.natCast_nonneg rodClearance).trans hGuard
  obtain ⟨hNest, hMin, hTouch, hShorts, hTrans, hWalls, hSpan, _⟩ :=
    Z.oriented_parking_geometry rodMinimum (max cutoff minimum) rawBound rodClearance phasePad 0
      hRod hShort hRaw hRodPad hContactPad hRodWall hGuard hGuard0 hPos
  intro p
  let clip := Z.ports.orientedParkingClip p
  have hN := Z.ports.clipNormal_eq p
  have hNormal := (Z.normal_far p clip.normal hN).1
  have hW := Z.normal_wall p clip.normal hN
  have hPos' : clip.footprint.lower clip.normal < clip.footprint.upper clip.normal :=
    lt_of_sub_pos ((Int.ofNat_lt.mpr hPos).trans_le hNormal)
  have hWall := Int.ofNat_le.mpr ((le_max_right _ _).trans hPad)
  exact ⟨⟨hPos', fun j hj => by simpa only [min_self] using hShorts p j hj,
    ⟨hW.1.imp_right (hWall.trans ·), hW.2.imp_right (hWall.trans ·)⟩, hFar p⟩,
    ⟨hNest p, hMin p, fun j hj => (hShorts p j hj).2, hTrans p, hWalls p, hSpan p⟩,
    (Int.ofNat_le.mpr hWidth).trans hNormal, hTouch p⟩

end ScheduledMovieRealization.UpperCapMachineOutput

namespace FixedRunParking.UnaryParkingConnectors

theorem reflectedRetimed_outsideGeometry {ι κ : Type} {P : Finset (Box 4)} {M : ℕ+} {movie : Fin 4}
    {ambient : HalfOpenLatticeBox 3} {I : Finset ι} {source : ι → PeriodicMovieClip M movie}
    {J : Finset κ} {obstacle : κ → HalfOpenLatticeBox 3} {gap margin : ℕ} {start finish : ℤ}
    {R : FixedRunParking M movie ambient I source J obstacle gap margin}
    {C : LiteralMovieChronology start finish M} {hCount : C.count = I.card} {arrival : ℤ} {minWidth : ℕ}
    (D : UnaryParkingConnectors (P := P) R C hCount arrival minWidth)
    {cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum : ℕ}
    (stock : ∀ p : ↥I, OutsidePortGeometry ambient (source p.val)
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum)
    (hMargin : rodClearance ≤ margin) (Y : ↥I → StraightMovieBridge M movie)
    (hOut : ∀ p, (Y p).outgoing = (D.Y p).outgoing) (p : ↥I) :
    OutsidePortGeometry ambient ((Y p).reflect 0).outgoing
      cutoff minimum pad rawBound sourceGuard rodMinimum rodClearance exteriorMinimum := by
  have hFoot : ((Y p).reflect 0).outgoing.footprint = (R.parked p.val).footprint := by
    change (Y p).outgoing.footprint = _
    rw [hOut p, D.Yfoot p]
  have hAxis : ((Y p).reflect 0).outgoing.normal = (source p.val).normal := by
    change (Y p).outgoing.normal = _
    rw [hOut p, D.departingExact p]
    rfl
  refine (stock p).transport (R.shift p.val) (R.normal_fixed p.val p.property) hAxis hFoot ?_ ?_
  · rw [hFoot]
    exact R.nested p.val p.property
  · intro j hj
    have hj' : j ≠ (source p.val).normal := hAxis ▸ hj
    obtain ⟨hl, hu⟩ := R.transverse_margin p.val p.property j hj'
    rw [hFoot]
    have hm := Int.ofNat_le.mpr hMargin
    change ambient.lower j + (margin : ℤ) ≤ (R.parked p.val).footprint.lower j at hl
    change (R.parked p.val).footprint.upper j + (margin : ℤ) ≤ ambient.upper j at hu
    exact ⟨by omega, by omega⟩

end FixedRunParking.UnaryParkingConnectors
end ContinuousRectangleTilings


