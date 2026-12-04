-- Prove2me | Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
-- name    : RectangleTilingsProtectedPositiveUnion
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:51:18.295764+00:00
-- url     : https://prove2.me/theorems/aa266e9c-9388-5215-8550-a617a6f247c2
-- title:
--   RectangleTilingsProtectedPositiveUnion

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
import Definitions.hex_04.hex_8b.Def_RectangleTilingsProtectedRunPlacement
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_17.hex_59.Def_RectangleTilingsProtectedCorePlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes

/-!
# Positive unions of colocated protected core and face packets

The two kinds use one common private index alphabet. Different packets
are disjoint by coordinate geometry, and each packet keeps its own internal
tiling and literal charge contribution.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

inductive CoreRodPaletteKind where
  | core (cuts : Finset (Fin 4))
  | rod (face run : Fin 4)

def CoreRodPaletteKind.IsProper : CoreRodPaletteKind → Prop
  | .core cuts => cuts.card ≤ 3
  | .rod _ _ => True

def CoreRodPalette (B : HalfOpenLatticeBox 4) (center : Site 4)
    (extent pitch clearance : ℤ) (slot : ℕ) : CoreRodPaletteKind → Type
  | .core cuts => ProtectedCorePalette B center extent pitch clearance cuts slot
  | .rod face run => ProtectedRodPalette B center extent pitch clearance face run slot

def CoreRodPalette.enlarge_extent {B : HalfOpenLatticeBox 4} {center : Site 4}
    {extent extent' pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (T : CoreRodPalette B center extent pitch clearance slot kind) (he : extent ≤ extent') :
    CoreRodPalette B center extent' pitch clearance slot kind := by
  cases kind with
  | core cuts =>
    refine ⟨T.side, ?_, T.free_lane⟩
    intro i hi
    have h := T.cut_tube i hi
    exact ⟨by omega, by omega⟩
  | rod face run =>
    refine ⟨T.side, ?_, T.free_lane⟩
    have h := T.face_tube
    exact ⟨by omega, by omega⟩



structure ProtectedPositivePacket (P : Finset (Box 4)) (center : Site 4)
    (extent pitch clearance : ℤ) (slot : ℕ) (kind : CoreRodPaletteKind) where
  count : ℕ
  box : Fin count → HalfOpenLatticeBox 4
  internal_disjoint : Pairwise fun k l => Disjoint (box k).cells (box l).cells
  palette : ∀ k, CoreRodPalette (box k) center extent pitch clearance slot kind
  tiling : FiniteRegionTiling P (Finset.univ.biUnion (fun k => (box k).finsetCells))

def ProtectedPositivePacket.region {P : Finset (Box 4)} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (T : ProtectedPositivePacket P center extent pitch clearance slot kind) : Finset (Site 4) :=
  Finset.univ.biUnion (fun k => (T.box k).finsetCells)

/-- One common extent can cover different finite compact and rod catalogues.
This changes no physical box or literal charge. -/
def ProtectedPositivePacket.enlarge_extent {P : Finset (Box 4)} {center : Site 4}
    {extent extent' pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (T : ProtectedPositivePacket P center extent pitch clearance slot kind) (he : extent ≤ extent') :
    ProtectedPositivePacket P center extent' pitch clearance slot kind where
  count := T.count
  box := T.box
  internal_disjoint := T.internal_disjoint
  palette k := (T.palette k).enlarge_extent he
  tiling := T.tiling







theorem protectedRunBox_union {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3}
    {M a : ℕ} {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (level : ℤ) :
    Finset.univ.biUnion (fun k => (protectedRunBox packet level k).finsetCells) =
      packet.shiftedRegion level := by
  ext u
  simp only [protectedRunBox, HalfOpenLatticeBox.finsetCells_translate_image,
    CenteredPositiveRunPacket.shiftedRegion, CenteredPositiveRunPacket.region,
    Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  aesop

def CenteredPositiveRunPacket.toProtectedPositivePacket
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a K : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (center : Site 4) (pitch clearance : ℤ) (slot : ℕ) (side : Fin 4 → Bool)
    (packet : CenteredPositiveRunPacket P run axes M a hM c
      (protectedRunOrigin run center pitch clearance slot side) guard start L hL m)
    (hm : m ≤ K) (hwidth : (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch) :
    ProtectedPositivePacket P center ((a * M : ℕ) : ℤ) pitch clearance slot
      (.rod (run.succAbove (axes 0)) run) where
  count := m
  box := protectedRunBox packet (center (run.succAbove (axes 0)))
  internal_disjoint k l hne := HalfOpenLatticeBox.disjoint_translate (packet.disjoint hne) _
  palette k := packet.protected_palette center pitch clearance slot side hm hwidth k
  tiling := by rw [protectedRunBox_union]; exact packet.shifted_tiling _

theorem runGeometryCells_eq_finsetCells_palette {d : ℕ} (B : HalfOpenLatticeBox d) :
    runGeometryCells B = B.finsetCells := by
  ext u
  rw [mem_runGeometryCells, B.mem_finsetCells_iff]

def ProtectedCoreRelocation.toProtectedPositivePacket {M : ℕ} {P : Finset (Box 4)}
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation M B stratum center extent pitch clearance padding cuts slot)
    (h : FiniteRegionTiling P (runGeometryCells B)) :
    ProtectedPositivePacket P center extent pitch clearance slot (.core cuts) where
  count := 1
  box := fun _ => B.translate T.shift
  internal_disjoint k l hne := False.elim (hne (Subsingleton.elim k l))
  palette _ := T.palette
  tiling := by
    have ht := T.tiling h
    rw [runGeometryCells_eq_finsetCells_palette] at ht
    simpa using ht

end ContinuousRectangleTilings


