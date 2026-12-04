-- Prove2me | Theorems.hex_3c.hex_6f.Thm_ContinuousRectangleTilings_exists_actual_original_run_request_family
-- name    : ContinuousRectangleTilings.exists_actual_original_run_request_family
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:23:07.066482+00:00
-- url     : https://prove2.me/theorems/3c6f7230-1e81-5608-8114-a4534a119a4b
-- title:
--   A protected packet family for an actual original run request
-- statement:
--   For a run request chosen from the actual regulated coarse geometry, with the stated width, pitch, color and phase constraints, the theorem gives a bounded family of protected packets in its assigned slot. The family satisfies the physical directional conditions and realizes the exact signed target charge vector of the chosen request.
-- source:
--   Lean project Theorems/RectangleTilingsActualRunRequestFamilies.lean, lines 21–142. Original paper continuous-rectangle-tilings-d1-to-d4.tex, §4, face fragments and simultaneous placement (lines 169–192).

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
import Definitions.hex_e1.hex_01.Def_RectangleTilingsRunRequestEdgeEquiv
import Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_b1.hex_79.Def_RectangleTilingsProtectedFamilySelection
import Definitions.hex_81.hex_89.Def_RectangleTilingsProtectedFamilyDirectionalSelection
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_9e.hex_f8.Def_RectangleTilingsOriginalRunSourceTargets
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_65.hex_f2.Def_RectangleTilingsDirectionalModuli
import Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_96.hex_ca.Def_RectangleTilingsActualWholeClassSelection
import Definitions.hex_52.hex_cd.Def_RectangleTilingsActualGlobalPaletteSeparation
import Definitions.hex_3a.hex_1b.Def_RectangleTilingsActualCompactRequests
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Positive families for every actual original-run request

The actual selected edge fixes both physical owners and its unchanged
normal interval. Genuine source padding supplies the terminal endpoint
guards. A uniform finite weight alphabet chooses the packet count before
the physical guard and positions, and the reserved run decoration fixes
its actual private slot.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ContinuousRectangleTilings.exists_actual_original_run_request_family
    {P : Finset (Box 4)} (hP : TwoAxisCondition P) (terminal g0 a A : ℕ)
    (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ K : ℕ, ∀ {nearFactor gap extent pitch clearance colors G B0 reach margin meshBound base h0 window N components : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4)
      (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
      (selected : WholeClassSelectorFamily P R (augmentedRoutingPeriod g0 terminal) base h0 A window N)
      (_hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
      (x : FreeBinaryShift 4) (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x)
      (negative : Bool) (color : ℕ → ℕ)
      (_hcolorBound : ∀ k ∈ jointPalettePotentialRequests F R reach margin components (actualCoarseChartBound 4 3) x r.1,
        color k < colors),
      (∀ j, (R j : ℕ) ≤ meshBound) → meshBound ≤ F.scale →
      7 * F.scale ≤ reach → margin ≤ F.scale →
      base + augmentedRoutingPeriod g0 terminal + h0 ≤ 3 * F.scale → g0 ≤ h0 → g0 ≤ margin →
      18 ≤ nearFactor → a * augmentedRoutingPeriod g0 terminal ≤ extent →
      a * augmentedRoutingPeriod g0 terminal ≤ gap → 2 * clearance + (3 * colors) * pitch ≤ gap →
      (K : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch →
      2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0 → g0 ≤ G → G ≤ clearance →
      a * augmentedRoutingPeriod g0 terminal + G ≤ gap → paletteTubeRadius (3 * colors) pitch clearance + G ≤ gap →
      ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance,
        T.carrierCount ≤ K ∧
        (∀ center ∈ T.centers, ∀ i, r.1 i + center i ∈ actualEndpointLevels F x 8 r.1 i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          U.slot = 3 * color (decoratedPaletteCode r.2.val
            (Sum.inr (Sum.inl ()) : JointPaletteDecoration components (actualCoarseChartBound 4 3))) + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x r.1 terminal g0 B0 G ∧
        ∀ H, T.positiveRegion.normalizedVector F x r.1 H = originalRunCodeTarget selected hM negative x r.1 r.2.val H := by sorry
