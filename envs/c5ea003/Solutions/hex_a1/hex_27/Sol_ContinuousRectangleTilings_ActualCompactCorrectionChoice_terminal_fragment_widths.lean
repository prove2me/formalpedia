-- Prove2me | solution 1 for ContinuousRectangleTilings.ActualCompactCorrectionChoice.terminal_fragment_widths
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:08:24.833338+00:00
-- url     : https://prove2.me/submissions/496be1b3-4466-457a-aba2-cdbc6bedba38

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
import Definitions.hex_e5.hex_77.Def_RectangleTilingsCompactRelocation
import Definitions.hex_65.hex_f2.Def_RectangleTilingsDirectionalModuli
import Definitions.hex_b1.hex_30.Def_RectangleTilingsTerminalRunFragments
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_ee.hex_c1.Def_RectangleTilingsSignedPalettes
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_17.hex_59.Def_RectangleTilingsProtectedCorePlacement
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_48.hex_3d.Def_RectangleTilingsSignedPositiveCorrections
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_6a.hex_3c.Def_RectangleTilingsActualPaletteCapacity
import Definitions.hex_9e.hex_f3.Def_RectangleTilingsActualCompactFamilyPlacement
import Definitions.hex_8f.hex_2f.Def_RectangleTilingsActualCompactCorrectionGeometry
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_8f.hex_e6.Def_RectangleTilingsActualCompactPositiveFamilies
import Theorems.hex_11.hex_d8.Thm_ContinuousRectangleTilings_BoundedActualRunPacketChoice_owner_fragment_widths

/-!
# Literal endpoint corrections for compact relocation

The hull stays in one actual owner stratum in the moving coordinate.
A common projected routing on this hull restricts to both end corrections.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators





theorem compactRelocationRun_endpoints {d : ℕ} (B : HalfOpenLatticeBox d)
    (i : Fin d) (D : ℕ) (upper : Bool) :
    let start := if upper then B.upper i else B.lower i
    (compactRelocationRun B i D upper).lower i = start ∧
      (compactRelocationRun B i D upper).upper i = start + (D : ℤ) := by
  simp [compactRelocationRun, HalfOpenLatticeBox.axisSlab]



























































end ContinuousRectangleTilings

end

/-!
# Actual compact correction routes with arbitrary private packet indices

The selected common route lies in the fixed finite actual charge catalogue.
Every active endpoint/edge request may then use its independently colored
private slot. Actual geometry supplies the face witnesses and room; the
literal normal interval, coefficient sign and full owner vector persist.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}

theorem move_commonSlot_mem_chart
    (C : ActualPrivateCompactComponent F x P M padding extent pitch clearance B slot)
    (i : Fin 4) (hB : ∀ j, B.lower j < B.upper j)
    (E : CommonIntervalSlot F x (C.placement.move i).hull (C.placement.move i).axis) :
    E.val ∈ nearbyAssignedBoxes F x 3 B.lower := by
  let move := C.placement.move i
  have hw : move.hull.lower move.axis < move.hull.upper move.axis := by
    have he := C.placement.move_base_width i move.axis
    have hp := hB move.axis
    have hd : (0 : ℤ) ≤ move.distance := Nat.cast_nonneg _
    simp only [SignedCompactMove.hull, compactRelocationHull, HalfOpenLatticeBox.axisSlab,
      Function.update_self]
    change move.base.upper move.axis - move.base.lower move.axis = _ at he
    omega
  obtain ⟨z, hz, he⟩ := Finset.mem_image.mp E.property
  have hzW := ((mem_literalSliceBox move.hull move.axis (move.hull.lower move.axis)
    ⟨le_rfl, hw⟩ z).mp ((mem_runGeometryCells _ _).mp hz)).1
  have hzS : z ∈ C.stratum.box.cells := by
    intro j
    have hn := C.placement.sweep i j
    exact ⟨hn.1.trans (hzW j).1, (hzW j).2.trans_le hn.2.2⟩
  exact he ▸ nearbyAssignedBoxes_mem F x 3 B.lower z (C.stratum.near z hzS)



end ActualPrivateCompactComponent



end ContinuousRectangleTilings

end

/-!
# Two moduli for routing and the directional terminal filler

The terminal filler retains its original modulus `M₀`. First obtain its
physical minimum `g0`, then choose routing period `g0 * M₀`. All original
tile sides still divide the routing period. Every nonzero routing-period
multiple has width at least `g0` and remains divisible by `M₀`.

Packet counts and bounded side catalogues are then fixed before asking the
terminal theorem for `G` and `L`. Private lane pitch may depend on `G`;
the individual bounded packet widths do not depend on that pitch.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem terminal_dvd_augmentedRoutingPeriod (g0 terminal : ℕ) : terminal ∣ augmentedRoutingPeriod g0 terminal :=
  ⟨g0, Nat.mul_comm _ _⟩

theorem minimum_le_augmentedRoutingPeriod {g0 terminal : ℕ} (ht : 0 < terminal) :
    g0 ≤ augmentedRoutingPeriod g0 terminal := by
  have h : 1 ≤ terminal := ht
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left g0 h



theorem nonzero_augmented_multiple {g0 terminal D : ℕ} (ht : 0 < terminal)
    (hD : 0 < D) (hdvd : augmentedRoutingPeriod g0 terminal ∣ D) :
    g0 ≤ D ∧ terminal ∣ D :=
  ⟨(minimum_le_augmentedRoutingPeriod ht).trans (Nat.le_of_dvd hD hdvd),
    (terminal_dvd_augmentedRoutingPeriod g0 terminal).trans hdvd⟩



/-- This is where the augmented period enters the actual compact moves.
The terminal filler still sees its original modulus. -/
theorem ProtectedCoreRelocation.nonzero_correction_terminal_width
    {g0 terminal : ℕ} (ht : 0 < terminal)
    {B stratum : HalfOpenLatticeBox 4} {center : Site 4} {extent pitch clearance padding : ℤ}
    {cuts : Finset (Fin 4)} {slot : ℕ}
    (T : ProtectedCoreRelocation (augmentedRoutingPeriod g0 terminal) B stratum center
      extent pitch clearance padding cuts slot)
    (i : Fin 4) (hD : 0 < (T.move i).distance) :
    g0 ≤ (T.move i).distance ∧ terminal ∣ (T.move i).distance :=
  nonzero_augmented_multiple ht hD (T.move_distance_dvd i)















end ContinuousRectangleTilings

end

/-!
# Terminal classification of actual compact-correction fragments

Routing uses `g0*M₀`; terminal admissibility uses `M₀`. Nonempty literal
fragments keep the full run side, so their designated base side remains
`M₀`-divisible and at least `g0`. Their other widths are bounded by the
fixed number `2*a*(g0*M₀)`, chosen before separation and ambient size.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem ActualCompactCorrectionChoice.terminal_fragment_widths_p2mProof_bc5de6d657c6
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
        (2 * (a * augmentedRoutingPeriod g0 terminal)) fragment := by
  let move := C.placement.move r.1
  have hB (i : Fin 4) : B.lower i < B.upper i := by
    have hp := C.original_minimum i
    have hg : (0 : ℤ) < g0 := by exact_mod_cast hg0
    have hh : (g0 : ℤ) ≤ padding := by exact_mod_cast hpad
    omega
  obtain ⟨d, hd, _⟩ := nearbyAssignedBoxes_site_witness F x 3 B.lower (C.move_commonSlot_mem_chart r.1 hB r.2.2.1)
  obtain ⟨e, he, _⟩ := nearbyAssignedBoxes_site_witness F x 3 B.lower (C.move_commonSlot_mem_chart r.1 hB r.2.2.2)
  have hend : (move.endpointRun r.2.1).upper move.axis - (move.endpointRun r.2.1).lower move.axis =
      (move.distance : ℤ) := by
    obtain ⟨hl, hu⟩ := compactRelocationRun_endpoints move.base move.axis move.distance r.2.1
    change (compactRelocationRun move.base move.axis move.distance r.2.1).upper move.axis -
      (compactRelocationRun move.base move.axis move.distance r.2.1).lower move.axis = _
    rw [hl, hu]
    ring
  have hDpos : 0 < move.distance := by
    obtain ⟨z, hz, _⟩ := hne
    have hz' : (chosen.packet.packet.box k).lower move.axis ≤ z move.axis ∧
        z move.axis < (chosen.packet.packet.box k).upper move.axis := hz move.axis
    have hl : (chosen.packet.packet.box k).lower move.axis = (move.endpointRun r.2.1).lower move.axis :=
      (chosen.literal k).1
    have hu : (chosen.packet.packet.box k).upper move.axis = (move.endpointRun r.2.1).upper move.axis :=
      (chosen.literal k).2
    have hp : (0 : ℤ) < move.distance := by omega
    exact_mod_cast hp
  have hperiod := C.placement.nonzero_correction_terminal_width ht r.1 hDpos
  have hlong : (g0 : ℤ) ≤ (move.endpointRun r.2.1).upper move.axis -
      (move.endpointRun r.2.1).lower move.axis := by
    rw [hend]
    exact_mod_cast hperiod.1
  obtain ⟨hmin, hbound, hrun⟩ := chosen.owner_fragment_widths ⟨d, hd⟩ ⟨e, he⟩ hg0 ha hlong k owner hne
  refine ⟨hmin, ?_⟩
  have hterminal : (terminal : ℤ) ∣
      (literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner)).upper move.axis -
        (literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner)).lower move.axis := by
    rw [hrun, hend]
    exact_mod_cast hperiod.2
  have hbound' : ∀ i ≠ move.axis,
      (literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner)).upper i -
        (literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner)).lower i ≤
          ((2 * (a * augmentedRoutingPeriod g0 terminal) : ℕ) : ℤ) := by
    intro i hi
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hbound i hi
  change (literalRunHoleKind movie move.axis).sideCondition terminal
    (2 * (a * augmentedRoutingPeriod g0 terminal))
    (literalBoxIntersection (chosen.packet.packet.box k) (F.boxAt x owner))
  by_cases hm : move.axis = movie
  · rw [literalRunHoleKind, dif_pos hm]
    simpa only [hm] using hbound'
  · rw [literalRunHoleKind, dif_neg hm]
    exact ⟨hterminal, hbound'⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.ActualCompactCorrectionChoice.terminal_fragment_widths_p2mProof_bc5de6d657c6 := @ContinuousRectangleTilings.ActualCompactCorrectionChoice.terminal_fragment_widths_p2mProof_bc5de6d657c6
