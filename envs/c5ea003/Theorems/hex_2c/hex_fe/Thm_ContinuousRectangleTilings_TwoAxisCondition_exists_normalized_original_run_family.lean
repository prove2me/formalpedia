-- Prove2me | Theorems.hex_2c.hex_fe.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_normalized_original_run_family
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_normalized_original_run_family
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:19:38.135773+00:00
-- url     : https://prove2.me/theorems/2cfeb513-e91f-5126-88a2-dc599416c28a
-- title:
--   Normalized physical family for an original routed run
-- statement:
--   A nonzero owner routing edge over an actual common interval gives a bounded relative protected packet family. Its packets are proper, have the specified private slot and internal guard, and satisfy the directional hole constraints. Its carrier charge equals the routed owner charge.
-- source:
--   Lean project Theorems/RectangleTilingsOriginalRunPacketFamilies.lean, lines 45–146. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §1, Theorem 1 (lines 45–56), §4, What has to be balanced (lines 141–167), §4, How the faces are filled (lines 169–192), §4, Why the remaining regions tile (lines 194–209).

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
import Definitions.hex_2c.hex_d8.Def_RectangleTilingsActualJointPrivateSlots
import Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_b1.hex_79.Def_RectangleTilingsProtectedFamilySelection
import Definitions.hex_81.hex_89.Def_RectangleTilingsProtectedFamilyDirectionalSelection
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_65.hex_f2.Def_RectangleTilingsDirectionalModuli
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_52.hex_cd.Def_RectangleTilingsActualGlobalPaletteSeparation
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Uniform normalized positive families for original run transfers

A genuine nonzero common-interval route edge and its actual negative owner
give the physical private packet. The original interval is unchanged; the
terminal hole uses the original designated run kind. Count is fixed from
the finite weight alphabet before the guard, coarse scale and positions.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_normalized_original_run_family
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (run : Fin 4) (terminal g0 a : ℕ)
    (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal)
    (W : Finset (RectangleChargeRing (ContinuousRectangleTilings.deleteAxisPalette P run))) :
    ∃ K : ℕ, ∀ {nearFactor gap slots pitch clearance G extent B0 : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
      (B : HalfOpenLatticeBox 4) {V : Type} [Fintype V] (owner : V → HalfOpenLatticeBox 4)
      (route : CommonIntervalOwnerRouting F x P B run owner) (D E : V),
      route.weight D E ≠ 0 → NegativeOwnerAtZero run ((owner D).translate (-p)) ((owner E).translate (-p)) →
      ∀ c, c ∈ W → -c ∈ W → ∀ (L : ℕ) (hL : augmentedRoutingPeriod g0 terminal ∣ L),
      0 < L → B.upper run = B.lower run + (L : ℤ) → ∀ slot : Fin slots,
      18 ≤ nearFactor → a * augmentedRoutingPeriod g0 terminal ≤ extent →
      a * augmentedRoutingPeriod g0 terminal ≤ gap → 2 * clearance + slots * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch →
      2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0 → g0 ≤ G → G ≤ clearance →
      a * augmentedRoutingPeriod g0 terminal + G ≤ gap → paletteTubeRadius slots pitch clearance + G ≤ gap →
      (EndpointBoundaryPadded ((owner D).lower run) ((owner D).upper run) (g0 : ℤ) (B.lower run) ∧
        EndpointBoundaryPadded ((owner D).lower run) ((owner D).upper run) (g0 : ℤ) (B.upper run)) →
      (EndpointBoundaryPadded ((owner E).lower run) ((owner E).upper run) (g0 : ℤ) (B.lower run) ∧
        EndpointBoundaryPadded ((owner E).lower run) ((owner E).upper run) (g0 : ℤ) (B.upper run)) →
      ∀ movie : Fin 4,
      ∃ T : RelativeProtectedPacketFamily P movie (11 * F.scale) extent pitch clearance,
        T.carrierCount ≤ K ∧
        (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot = slot.val ∧ U.internal_margin = G) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
          faceOwnerCharge (owner E) (owner D) H
            (projectedRunChargeMap P run (augmentedRoutingPeriod g0 terminal)
              (fun R hR => hM R hR run) (B.lower run) L hL c) := by sorry
