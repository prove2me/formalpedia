-- Prove2me | Theorems.hex_a1.hex_27.Thm_ContinuousRectangleTilings_ActualCompactCorrectionChoice_terminal_fragment_widths
-- name    : ContinuousRectangleTilings.ActualCompactCorrectionChoice.terminal_fragment_widths
-- status  : Proved
-- author  : @username
-- created : 2026-12-04T05:08:11.13848+00:00
-- url     : https://prove2.me/theorems/a1272a57-c52f-5a58-ad24-c2ecd1345bb3
-- title:
--   Width bounds for the owner fragments of terminal corrections
-- statement:
--   For a chosen correction box in the actual private compact component, intersect it with any coarse owner it meets. Under the lower-bound and terminal-depth assumptions, the fragment has all widths at least $g_0$ and satisfies the directional side bounds associated with the movie axis and the move axis.
-- source:
--   Lean project Theorems/RectangleTilingsTerminalRunFragments.lean, lines 22–91.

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
import Definitions.hex_b1.hex_30.Def_RectangleTilingsTerminalRunFragments
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_ee.hex_c1.Def_RectangleTilingsSignedPalettes
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_17.hex_59.Def_RectangleTilingsProtectedCorePlacement
import Definitions.hex_65.hex_f2.Def_RectangleTilingsDirectionalModuli
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_6a.hex_3c.Def_RectangleTilingsActualPaletteCapacity
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_8f.hex_e6.Def_RectangleTilingsActualCompactPositiveFamilies
import Definitions.hex_9e.hex_f3.Def_RectangleTilingsActualCompactFamilyPlacement
import Definitions.hex_3e.hex_9a.Def_RectangleTilingsActualCompactCorrectionRequests
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Terminal classification of actual compact-correction fragments

Routing uses `g0*M₀`; terminal admissibility uses `M₀`. Nonempty literal
fragments keep the full run side, so their designated base side remains
`M₀`-divisible and at least `g0`. Their other widths are bounded by the
fixed number `2*a*(g0*M₀)`, chosen before separation and ambient size.
-/

set_option autoImplicit false
noncomputable section

section
namespace ContinuousRectangleTilings
end ContinuousRectangleTilings
open ContinuousRectangleTilings

open scoped Classical

theorem ContinuousRectangleTilings.ActualCompactCorrectionChoice.terminal_fragment_widths
    {nearFactor gap g0 terminal padding extent pitch clearance componentSlot a K slots : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}
    (C : ActualPrivateCompactComponent F x P (augmentedRoutingPeriod g0 terminal)
      padding extent pitch clearance B componentSlot)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal)
    (route : ∀ i (_hD : 0 < (C.placement.move i).distance),
      CommonIntervalOwnerRouting F x P (C.placement.move i).hull (C.placement.move i).axis
        (fun E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis => E.val))
    (r : ActualCompactCorrectionRequest C) (slot : Fin slots)
    (chosen : ActualCompactCorrectionChoice C hM route a K r slot.val)
    (hg0 : 0 < g0) (ht : 0 < terminal) (hpad : g0 ≤ padding) (ha : g0 ≤ a)
    (k : Fin chosen.packet.packet.count) (owner : Site 4) (movie : Fin 4)
    (hne : ∃ z, z ∈ (chosen.packet.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) :
    let fragment := literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner)
    (∀ i, (g0 : ℤ) ≤ fragment.upper i - fragment.lower i) ∧
      (literalRunHoleKind movie (C.placement.move r.1).axis).sideCondition terminal
        (2 * (a * augmentedRoutingPeriod g0 terminal)) fragment := by sorry
