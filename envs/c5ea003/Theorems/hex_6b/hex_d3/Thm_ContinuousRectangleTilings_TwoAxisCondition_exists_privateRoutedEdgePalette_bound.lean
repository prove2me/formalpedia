-- Prove2me | Theorems.hex_6b.hex_d3.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_privateRoutedEdgePalette_bound
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_privateRoutedEdgePalette_bound
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:02:58.339651+00:00
-- url     : https://prove2.me/theorems/6bd3e8f1-59ac-5854-9491-5a890393c82b
-- title:
--   Uniform positive packets for a private routed edge
-- statement:
--   A nonzero common-interval routing edge with its two owners near a regulated face admits a bounded protected positive packet carrying a chosen catalogue charge. The packet extends over the exact common run interval, has bounded transverse widths and clearance, and contributes the prescribed signed charge to each edge owner.
-- source:
--   Lean project Theorems/RectangleTilingsPrivateRoutedEdgePalette.lean, lines 27–153. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_1a.hex_4b.Def_RectangleTilingsActualRunPaletteCapacity
import Definitions.hex_3e.hex_9a.Def_RectangleTilingsActualCompactCorrectionRequests
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Actual routed edges in arbitrary protected private slots

A nonzero common-interval transfer is placed at its genuine transverse
coarse face. The finite charge alphabet fixes the packet bound before
positions and private indices. Both orientations preserve the original
literal run interval and the entire owner-charge vector.
-/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_privateRoutedEdgePalette_bound {P : Finset (Box 4)}
    (hP : TwoAxisCondition P) (run : Fin 4) (M a : ℕ) (hMpos : 0 < M)
    (ha : 0 < a) (haM : Nat.ModEq M a 1)
    (hM : ∀ R ∈ P, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (W : Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run))) :
    ∃ K : ℕ, ∀ {nearFactor gap A slots pitch clearance guard : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
      (B : HalfOpenLatticeBox 4) {V : Type} [Fintype V] (owner : V → HalfOpenLatticeBox 4)
      (T : CommonIntervalOwnerRouting F x P B run owner) (D E : V),
      T.weight D E ≠ 0 → (owner D ∈ nearbyAssignedBoxes F x A anchor) →
      (owner E ∈ nearbyAssignedBoxes F x A anchor) →
      ∀ (c : RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run)), c ∈ W → -c ∈ W →
      ∀ (L : ℕ) (hL : M ∣ L), 0 < L → B.upper run = B.lower run + (L : ℤ) →
      1 ≤ nearFactor * F.scale → a * M ≤ gap → 2 * clearance + slots * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch M a guard : ℤ) ≤ pitch → ∀ slot : Fin slots,
      ∃ face : Fin 4, face ≠ run ∧
        ∃ packet : ActualProtectedPositivePacket F x P A (A + 3) (a * M) pitch clearance anchor
          slot.val (.rod face run), packet.packet.count ≤ K ∧
          (∀ k, (packet.packet.box k).lower run = B.lower run ∧
            (packet.packet.box k).upper run = B.lower run + (L : ℤ)) ∧
          (∀ k j, j ≠ run → (a : ℤ) ≤ (packet.packet.box k).upper j - (packet.packet.box k).lower j ∧
            (packet.packet.box k).upper j - (packet.packet.box k).lower j ≤ 2 * ((a * M : ℕ) : ℤ)) ∧
          (∀ k, (a : ℤ) ≤ packet.center face - (packet.packet.box k).lower face ∧
            (a : ℤ) ≤ (packet.packet.box k).upper face - packet.center face) ∧
          (∀ k, FitsOrientedSharedFace (owner D) (owner E) face (packet.center face) (packet.packet.box k) ∨
            FitsOrientedSharedFace (owner E) (owner D) face (packet.center face) (packet.packet.box k)) ∧
          (Pairwise fun k l => (packet.packet.box k).SeparatedBy (packet.packet.box l) (guard : ℤ)) ∧
          ∀ H, actualCarrierVector F x P packet.region H = faceOwnerCharge (owner E) (owner D) H
            (projectedRunChargeMap P run M (fun R hR => hM R hR run) (B.lower run) L hL c) := by sorry
