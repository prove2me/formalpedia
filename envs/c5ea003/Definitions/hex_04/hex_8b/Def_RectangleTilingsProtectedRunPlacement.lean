-- Prove2me | Definitions.hex_04.hex_8b.Def_RectangleTilingsProtectedRunPlacement
-- name    : RectangleTilingsProtectedRunPlacement
-- status  : Definition
-- author  : @username
-- created : 2026-12-04T04:50:42.466345+00:00
-- url     : https://prove2.me/theorems/048b1fab-7d4d-567e-b4a3-2bf20ceea54c
-- title:
--   RectangleTilingsProtectedRunPlacement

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
import Definitions.hex_17.hex_59.Def_RectangleTilingsProtectedCorePlacement
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover

/-!
# Positive face packets inside protected private blocks

A private block is assigned to a whole finite packet. Its internal rods
retain their given normal intervals and their existing disjointness. This
also permits mixed positive/negative choices in the two bounded coordinates.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

def protectedRunOrigin (run : Fin 4) (center : Site 4) (pitch clearance : ℤ)
    (slot : ℕ) (side : Fin 4 → Bool) : Site 3 :=
  fun j => protectedLaneLower (center (run.succAbove j)) pitch clearance slot (side (run.succAbove j))

def protectedRunBox {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (level : ℤ) (k : Fin m) : HalfOpenLatticeBox 4 :=
  (packet.box k).translate (Pi.single (run.succAbove (axes 0)) level)

theorem CenteredPositiveRunPacket.protectedRun_normal
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {origin : Site 3} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (packet : CenteredPositiveRunPacket P run axes M a hM c origin guard start L hL m)
    (level : ℤ) (k : Fin m) :
    (protectedRunBox packet level k).lower run = start ∧
      (protectedRunBox packet level k).upper run = start + (L : ℤ) := by
  have hne : run ≠ run.succAbove (axes 0) := (Fin.succAbove_ne run (axes 0)).symm
  simpa only [protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply,
    Pi.single_eq_of_ne hne, zero_add] using packet.normal k

def CenteredPositiveRunPacket.protected_palette
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a K : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (center : Site 4) (pitch clearance : ℤ) (slot : ℕ) (side : Fin 4 → Bool)
    (packet : CenteredPositiveRunPacket P run axes M a hM c
      (protectedRunOrigin run center pitch clearance slot side) guard start L hL m)
    (hm : m ≤ K) (hwidth : (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch)
    (k : Fin m) :
    ProtectedRodPalette (protectedRunBox packet (center (run.succAbove (axes 0))) k)
      center ((a * M : ℕ) : ℤ) pitch clearance (run.succAbove (axes 0)) run slot := by
  refine ⟨side, ?_, ?_⟩
  · have hf := packet.face k
    simp only [protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.single_eq_same]
    exact ⟨by omega, by omega⟩
  · intro i hface hrun
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hrun
    have hj : j ≠ axes 0 := fun h => hface (congrArg run.succAbove h)
    have hlane := packet.lane k j hj
    have hp : ((a * M : ℕ) : ℤ) + (M : ℤ) + (guard : ℤ) =
        (positiveFacePacketPitch M a guard : ℤ) := by simp [positiveFacePacketPitch]
    rw [hp] at hlane
    have hp0 : (0 : ℤ) ≤ (positiveFacePacketPitch M a guard : ℤ) := Nat.cast_nonneg _
    have hlow : 0 ≤ (k.val : ℤ) * (positiveFacePacketPitch M a guard : ℤ) :=
      mul_nonneg (Nat.cast_nonneg _) hp0
    have hk : (k.val : ℤ) + 1 ≤ (K : ℤ) := by have h := k.isLt; omega
    have hhigh := mul_le_mul_of_nonneg_right hk hp0
    simp only [InProtectedLane, protectedRunBox, HalfOpenLatticeBox.translate, Pi.add_apply,
      Pi.single_eq_of_ne hface, zero_add]
    change protectedLaneLower (center (run.succAbove j)) pitch clearance slot
        (side (run.succAbove j)) ≤ (packet.box k).lower (run.succAbove j) ∧
      (packet.box k).upper (run.succAbove j) ≤
        protectedLaneLower (center (run.succAbove j)) pitch clearance slot
          (side (run.succAbove j)) + pitch
    dsimp only [protectedRunOrigin] at hlane
    have hg : (0 : ℤ) ≤ (guard : ℤ) := Nat.cast_nonneg _
    exact ⟨by omega, by omega⟩

theorem CenteredPositiveRunPacket.protected_fits
    {P : Finset (Box 4)} {run : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a K : ℕ}
    {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
    {c : RectangleChargeRing (deleteAxisPalette P run)} {guard : ℕ}
    {start : ℤ} {L : ℕ} {hL : M ∣ L} {m : ℕ}
    (center : Site 4) (pitch clearance : ℤ) (slot : ℕ) (side : Fin 4 → Bool)
    (packet : CenteredPositiveRunPacket P run axes M a hM c
      (protectedRunOrigin run center pitch clearance slot side) guard start L hL m)
    (hm : m ≤ K) (hwidth : (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch)
    (D E : HalfOpenLatticeBox 4)
    (hD : D.upper (run.succAbove (axes 0)) = center (run.succAbove (axes 0)))
    (hE : E.lower (run.succAbove (axes 0)) = center (run.succAbove (axes 0)))
    (hDroom : D.lower (run.succAbove (axes 0)) + ((a * M : ℕ) : ℤ) ≤ center (run.succAbove (axes 0)))
    (hEroom : center (run.succAbove (axes 0)) + ((a * M : ℕ) : ℤ) ≤ E.upper (run.succAbove (axes 0)))
    (hinterval : sharedFaceLower D E run ≤ start ∧ start + (L : ℤ) ≤ sharedFaceUpper D E run)
    (hroom : ∀ j, j ≠ run.succAbove (axes 0) → j ≠ run →
      sharedFaceLower D E j ≤ protectedLaneLower (center j) pitch clearance slot (side j) ∧
      protectedLaneLower (center j) pitch clearance slot (side j) + pitch ≤ sharedFaceUpper D E j)
    (k : Fin m) :
    FitsOrientedSharedFace D E (run.succAbove (axes 0)) (center (run.succAbove (axes 0)))
      (protectedRunBox packet (center (run.succAbove (axes 0))) k) := by
  let hp := packet.protected_palette center pitch clearance slot side hm hwidth k
  refine ⟨hD, hE, ?_, ?_, ?_⟩
  · exact (by have h := hp.face_tube.1; omega)
  · exact (by have h := hp.face_tube.2; omega)
  · intro j hj
    by_cases hrun : j = run
    · subst j
      rw [(packet.protectedRun_normal (center (run.succAbove (axes 0))) k).1,
        (packet.protectedRun_normal (center (run.succAbove (axes 0))) k).2]
      exact hinterval
    · have hlane := hp.free_lane j hj hrun
      have hside : hp.side = side := rfl
      rw [hside] at hlane
      have hr := hroom j hj hrun
      exact ⟨hr.1.trans hlane.1, hlane.2.trans hr.2⟩



/-- Explicit physical room in one literal shared face. -/
structure ProtectedRunFaceRoom (D E : HalfOpenLatticeBox 4) (center : Site 4)
    (face run : Fin 4) (extent pitch clearance : ℤ) (slot : ℕ)
    (side : Fin 4 → Bool) (start : ℤ) (L : ℕ) : Prop where
  negative_face : D.upper face = center face
  positive_face : E.lower face = center face
  negative_room : D.lower face + extent ≤ center face
  positive_room : center face + extent ≤ E.upper face
  literal_interval : sharedFaceLower D E run ≤ start ∧ start + (L : ℤ) ≤ sharedFaceUpper D E run
  private_room : ∀ j, j ≠ face → j ≠ run →
    sharedFaceLower D E j ≤ protectedLaneLower (center j) pitch clearance slot (side j) ∧
      protectedLaneLower (center j) pitch clearance slot (side j) + pitch ≤ sharedFaceUpper D E j



end ContinuousRectangleTilings


