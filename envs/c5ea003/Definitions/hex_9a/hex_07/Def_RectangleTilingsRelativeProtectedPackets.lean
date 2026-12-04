-- Prove2me | Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
-- name    : RectangleTilingsRelativeProtectedPackets
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T05:09:36.575869+00:00
-- url     : https://prove2.me/theorems/9a07582c-2c0a-5f18-b13a-2a0a2c164725
-- title:
--   RectangleTilingsRelativeProtectedPackets

import Mathlib.Data.Int.ModEq
import Mathlib.Logic.Encodable.Pi
import Mathlib.Logic.Encodable.Basic
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Order.PiLex
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Init
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Piecewise
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.RingTheory.Ideal.Span
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Definitions.hex_5a.hex_b5.Def_RectangleTilingsJointPaletteLocalCodes
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_2c.hex_29.Def_RectangleTilingsDirectionalResidualTranslation
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes

/-!
# Relative protected positive packets

The complete geometric packet, private index, internal medium separation
and per-carrier directional labels live in relative coordinates. Actual
realization requires only the already-proved endpoint membership condition.
Every box, original tiling and charge region translates literally.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem protectedLaneLower_add (center shift pitch clearance : ℤ) (slot : ℕ) (side : Bool) :
    protectedLaneLower (shift + center) pitch clearance slot side = shift + protectedLaneLower center pitch clearance slot side := by
  cases side <;> simp only [protectedLaneLower, Bool.false_eq_true, if_false, if_true] <;> ring

theorem InProtectedLane.translate {d : ℕ} {B : HalfOpenLatticeBox d} {center : Site d}
    {pitch clearance : ℤ} {slot : ℕ} {side : Bool} {i : Fin d}
    (h : InProtectedLane B center pitch clearance slot side i) (g : Site d) :
    InProtectedLane (B.translate g) (g + center) pitch clearance slot side i := by
  simp only [InProtectedLane, HalfOpenLatticeBox.translate, Pi.add_apply, protectedLaneLower_add]
  exact ⟨by have hh := h.1; omega, by have hh := h.2; omega⟩

def CoreRodPalette.translate {B : HalfOpenLatticeBox 4} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (h : CoreRodPalette B center extent pitch clearance slot kind) (g : Site 4) :
    CoreRodPalette (B.translate g) (g + center) extent pitch clearance slot kind := by
  cases kind with
  | core cuts =>
    refine ⟨h.side, ?_, fun i hi => (h.free_lane i hi).translate g⟩
    intro i hi
    have ht := h.cut_tube i hi
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    constructor <;> omega
  | rod face run =>
    refine ⟨h.side, ?_, fun i hf hr => (h.free_lane i hf hr).translate g⟩
    have ht := h.face_tube
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply]
    constructor <;> omega

def ProtectedPositivePacket.translate {P : Finset (Box 4)} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (T : ProtectedPositivePacket P center extent pitch clearance slot kind) (g : Site 4) :
    ProtectedPositivePacket P (g + center) extent pitch clearance slot kind where
  count := T.count
  box k := (T.box k).translate g
  internal_disjoint := fun _ _ hne => HalfOpenLatticeBox.disjoint_translate (T.internal_disjoint hne) g
  palette k := (T.palette k).translate g
  tiling := by
    have ht := T.tiling.translate_image g
    simpa only [Finset.biUnion_image, HalfOpenLatticeBox.finsetCells_translate_image] using ht

theorem ProtectedPositivePacket.translate_region {P : Finset (Box 4)} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (T : ProtectedPositivePacket P center extent pitch clearance slot kind) (g : Site 4) :
    (T.translate g).region = T.region.image (fun z => g + z) := by
  change (Finset.univ.biUnion (fun k : Fin T.count => ((T.box k).translate g).finsetCells)) =
    (Finset.univ.biUnion (fun k : Fin T.count => (T.box k).finsetCells)).image (fun z => g + z)
  rw [Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro k _
  exact (T.box k).finsetCells_translate_image g

structure RelativeProtectedPacket (P : Finset (Box 4)) (movie : Fin 4) (window extent pitch clearance : ℕ) where
  center : Site 4
  slot : ℕ
  kind : CoreRodPaletteKind
  geometry : ProtectedPositivePacket P center (extent : ℤ) (pitch : ℤ) (clearance : ℤ) slot kind
  bound : ∀ k z, z ∈ (geometry.box k).cells → z ∈ latticeCube 4 window
  internal_margin : ℕ
  internal_separated : Pairwise fun k l => (geometry.box k).SeparatedBy (geometry.box l) (internal_margin : ℤ)
  hole_kind : Fin geometry.count → DirectionalHoleKind movie

namespace RelativeProtectedPacket

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}

def positiveRegion (T : RelativeProtectedPacket P movie window extent pitch clearance) : RelativePositiveRegion P window where
  region := T.geometry.region
  bound z hz := by
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hz
    exact T.bound k z (((T.geometry.box k).mem_finsetCells_iff z).mp hk)
  tiling := T.geometry.tiling

def atAnchor {nearFactor gap A R : ℕ} (T : RelativeProtectedPacket P movie window extent pitch clearance)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ i, anchor i + T.center i ∈ actualEndpointLevels F x A anchor i) :
    ActualProtectedPositivePacket F x P A R extent pitch clearance anchor T.slot T.kind where
  center := anchor + T.center
  packet := T.geometry.translate anchor
  levels := hreal
  near k z hz := by
    have hw : z - anchor ∈ (T.geometry.box k).cells := by
      intro i
      have hi := hz i
      change ((T.geometry.box k).translate anchor).lower i ≤ z i ∧ z i < ((T.geometry.box k).translate anchor).upper i at hi
      simp only [HalfOpenLatticeBox.translate, Pi.add_apply] at hi
      change (T.geometry.box k).lower i ≤ z i - anchor i ∧ z i - anchor i < (T.geometry.box k).upper i
      constructor <;> omega
    have hb := (mem_latticeCube (z - anchor)).mp (T.bound k (z - anchor) hw)
    intro i
    have ht : (window : ℤ) ≤ R * F.scale := by exact_mod_cast hwindow
    simpa only [Pi.sub_apply] using (hb i).trans ht



end RelativeProtectedPacket

def ActualProtectedPositivePacket.normalizeProtected
    {nearFactor gap A R extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (movie : Fin 4) (holeKind : Fin T.packet.count → DirectionalHoleKind movie) (margin : ℕ)
    (hsep : Pairwise fun k l => (T.packet.box k).SeparatedBy (T.packet.box l) (margin : ℤ)) :
    RelativeProtectedPacket P movie (R * F.scale) extent pitch clearance where
  center := -anchor + T.center
  slot := slot
  kind := kind
  geometry := T.packet.translate (-anchor)
  bound k z hz := by
    have hw : anchor + z ∈ (T.packet.box k).cells := by
      intro i
      have hi := hz i
      change ((T.packet.box k).translate (-anchor)).lower i ≤ z i ∧ z i < ((T.packet.box k).translate (-anchor)).upper i at hi
      simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply] at hi
      change (T.packet.box k).lower i ≤ anchor i + z i ∧ anchor i + z i < (T.packet.box k).upper i
      constructor <;> omega
    have hn := T.near k (anchor + z) hw
    apply (mem_latticeCube z).mpr
    intro i
    simpa only [Pi.add_apply, add_sub_cancel_left] using hn i
  internal_margin := margin
  internal_separated := fun _ _ hne => (hsep hne).translate (-anchor)
  hole_kind := holeKind



end ContinuousRectangleTilings


