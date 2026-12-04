-- Prove2me | Theorems.hex_3c.hex_40.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_normalized_compact_array_family
-- name    : ContinuousRectangleTilings.TwoAxisCondition.exists_normalized_compact_array_family
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:23:13.918479+00:00
-- url     : https://prove2.me/theorems/3c4081db-8b3e-5259-a94a-85aa0c467d00
-- title:
--   Protected normalized packets for a compact carrier family
-- statement:
--   Given a finite family of positive compact carriers in the regulated coarse geometry, with the stated strata, endpoint and color bounds, the theorem produces a bounded packet family. Its packet codes use distinct protected slots and its physical geometry satisfies the directional conditions. The resulting positive region has the same actual coarse-box charge vector as the original family.
-- source:
--   Lean project Theorems/RectangleTilingsNormalizedCompactArrayFamilies.lean, lines 20–157. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face fragments and simultaneous placement (lines 169–192).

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
import Definitions.hex_9d.hex_fe.Def_RectangleTilingsActualRequestWindows
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_b1.hex_79.Def_RectangleTilingsProtectedFamilySelection
import Definitions.hex_81.hex_89.Def_RectangleTilingsProtectedFamilyDirectionalSelection
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_65.hex_f2.Def_RectangleTilingsDirectionalModuli
import Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_52.hex_cd.Def_RectangleTilingsActualGlobalPaletteSeparation
import Definitions.hex_3a.hex_1b.Def_RectangleTilingsActualCompactRequests
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Positive normalized compact arrays from actual joint private colors

Private compact placements, all literal signed correction routes and
their positive packets are constructed here. Their union retains the
complete original array vector and genuine terminal directional holes.
The packet count is fixed before the guard and regulated geometry.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ContinuousRectangleTilings.TwoAxisCondition.exists_normalized_compact_array_family
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (terminal g0 a : ℕ)
    (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ K : ℕ, ∀ {nearFactor gap extent pitch clearance colors G B0 bound reach margin : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
      (R : Box 4) (code : ℕ) (_hcode : code ∈ actualRunCandidateCodes F R reach margin x p)
      {ι : Type} (S : Finset ι) (B : ι → HalfOpenLatticeBox 4) (tile : ι → ↥P)
      (_hcard : S.card ≤ bound)
      (color : ℕ → ℕ)
      (_hcolorBound : ∀ k ∈ jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p,
        color k < colors)
      (_hcolorInj : Set.InjOn color
        (jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p : Set ℕ)),
      (∀ j ∈ S, ∀ i, (a : ℤ) ≤ (B j).upper i - (B j).lower i ∧
        (B j).upper i - (B j).lower i ≤ (extent : ℤ)) →
      (∀ j ∈ S, ∀ i, ((tile j).val i : ℤ) ∣ (B j).upper i - (B j).lower i) →
      (∀ j ∈ S, (actualCoreCuts F x (B j)).card ≤ 3) →
      (∀ j ∈ S, CoordinateDistLE (5 * F.scale) (B j).lower p) →
      (∀ j ∈ S, ∀ i level, level ∈ actualEndpointLevels F x 3 (B j).lower i →
        ((B j).lower i = level ∨ (a : ℤ) ≤ |(B j).lower i - level|) ∧
          ((B j).upper i = level ∨ (a : ℤ) ≤ |(B j).upper i - level|)) →
      (∀ j ∈ S, FiniteRegionTiling P (B j).finsetCells) →
      (∀ j ∈ S, ∃ T : ActualAtomicStratum F x (B j) (actualCoreCuts F x (B j)),
        BoxEndpointsPadded (B j) T.box (a : ℤ)) →
      38 ≤ nearFactor → max extent (a * augmentedRoutingPeriod g0 terminal) ≤ clearance →
      max extent (a * augmentedRoutingPeriod g0 terminal) + 2 * paletteTubeRadius (3 * colors) pitch clearance ≤ gap →
      (extent : ℤ) + (augmentedRoutingPeriod g0 terminal : ℤ) + (a : ℤ) ≤ pitch →
      (K : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch →
      a ≤ gap → extent ≤ B0 → 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0 →
      g0 ≤ G → G ≤ clearance → max extent (a * augmentedRoutingPeriod g0 terminal) + G ≤ gap →
      paletteTubeRadius (3 * colors) pitch clearance + G ≤ gap →
      ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale)
          (max extent (a * augmentedRoutingPeriod g0 terminal)) pitch clearance,
        T.carrierCount ≤ bound * (1 + (8 * (actualCoarseChartBound 4 3)^2) * K) ∧
        (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          ∃ decoration : JointPaletteDecoration bound (actualCoarseChartBound 4 3),
            U.slot = 3 * color (decoratedPaletteCode code decoration) + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
          ∑ j ∈ S, actualCarrierVector F x P (B j).finsetCells H := by sorry
