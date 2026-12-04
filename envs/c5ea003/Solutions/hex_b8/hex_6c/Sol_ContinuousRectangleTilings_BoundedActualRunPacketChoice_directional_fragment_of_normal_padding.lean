-- Prove2me | solution 1 for ContinuousRectangleTilings.BoundedActualRunPacketChoice.directional_fragment_of_normal_padding
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:18:10.866483+00:00
-- url     : https://prove2.me/submissions/3fd0f7bb-d2d9-48db-ba52-603960932ec0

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
import Definitions.hex_16.hex_99.Def_RectangleTilingsPaletteBoundaryGaps
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_52.hex_cd.Def_RectangleTilingsActualGlobalPaletteSeparation
import Definitions.hex_65.hex_f2.Def_RectangleTilingsDirectionalModuli
import Definitions.hex_2c.hex_d8.Def_RectangleTilingsActualJointPrivateSlots
import Definitions.hex_b1.hex_30.Def_RectangleTilingsTerminalRunFragments
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_8e.hex_5b.Def_RectangleTilingsActualCompactSourceBounds
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_8f.hex_e6.Def_RectangleTilingsActualCompactPositiveFamilies
import Theorems.hex_11.hex_d8.Thm_ContinuousRectangleTilings_BoundedActualRunPacketChoice_owner_fragment_widths

/-!
# Actual finite endpoint atoms and full normal-owner strata

Atoms are cut by literal endpoints of nearby assigned coarse boxes. Their
positive widths are consequences of regulated level separation. The atom
containing a reference coordinate can be chosen inside that reference's
actual coarse owner, so its reach is at most three coarse scales.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical









theorem actualEndpointLevels_separated {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center : Site d) (hA : 2 * A ≤ nearFactor) (i : Fin d)
    {a b : ℤ} (ha : a ∈ actualEndpointLevels F x A center i)
    (hb : b ∈ actualEndpointLevels F x A center i) (hne : a ≠ b) :
    (gap : ℤ) < |a - b| := by
  obtain ⟨B, hB, ha⟩ := (mem_actualEndpointLevels F x A center i a).mp ha
  obtain ⟨C, hC, hb⟩ := (mem_actualEndpointLevels F x A center i b).mp hb
  obtain ⟨u, hu, huc⟩ := nearbyAssignedBoxes_site_witness F x A center hB
  obtain ⟨v, hv, hvc⟩ := nearbyAssignedBoxes_site_witness F x A center hC
  have hclose : CoordinateDistLE (nearFactor * F.scale) v u :=
    (hvc.triangle huc.symm).mono (by nlinarith)
  rw [← hu] at ha
  rw [← hv] at hb
  exact F.boxAt_levels_separated x hclose ha hb hne



























end ContinuousRectangleTilings

end

/-!
# Global separation at actual, possibly different, coarse levels

The private palettes need not share a junction or a chart. Equal base levels
use distinct private indices; different actual base levels use regulated
separation. A common intersection supplies the required nearby-anchor bound.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem InProtectedLane.bounded_tube {d : ℕ} {B : HalfOpenLatticeBox d} {center : Site d}
    {slots pitch clearance s : ℕ} {side : Bool} {i : Fin d}
    (h : InProtectedLane B center (pitch : ℤ) (clearance : ℤ) s side i) (hs : s < slots) :
    center i - (paletteTubeRadius slots pitch clearance : ℤ) ≤ B.lower i ∧
      B.upper i ≤ center i + (paletteTubeRadius slots pitch clearance : ℤ) := by
  have hs' : (s : ℤ) + 1 ≤ (slots : ℤ) := by omega
  have hp : 0 ≤ (pitch : ℤ) := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_right hs' hp
  have hl : 0 ≤ (s : ℤ) * (pitch : ℤ) := mul_nonneg (Nat.cast_nonneg _) hp
  have hc : 0 ≤ (clearance : ℤ) := Nat.cast_nonneg _
  rcases h with ⟨hlo, hhi⟩
  simp only [paletteTubeRadius, Nat.cast_add, Nat.cast_mul]
  cases side <;> simp only [protectedLaneLower, Bool.false_eq_true, if_false, if_true] at hlo hhi
  all_goals constructor <;> nlinarith













end ContinuousRectangleTilings

end

/-!
# Literal owner intersections of placed face-run packets

A packet box meets only its two actual face owners. Its designated run
interval is unchanged in either owner. The face depth and transverse
width metadata give the fixed physical minimum in every nonempty fragment.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem FitsOrientedSharedFace.intersecting_actual_owner
    {d nearFactor gap : ℕ} {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {D E B : HalfOpenLatticeBox d} {face : Fin d} {level : ℤ}
    (h : FitsOrientedSharedFace D E face level B)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (owner : Site d) (hne : ∃ z, z ∈ B.cells ∧ z ∈ (F.boxAt x owner).cells) :
    F.boxAt x owner = D ∨ F.boxAt x owner = E := by
  obtain ⟨z, hzB, hzH⟩ := hne
  have hz : F.boxAt x z = F.boxAt x owner := F.boxAt_agrees_on_box x hzH
  by_cases hl : z face < level
  · obtain ⟨u, hu⟩ := hD
    have hm := (h.owner_cells hzB).1 hl
    rw [← hu] at hm
    exact Or.inl (hz.symm.trans ((F.boxAt_agrees_on_box x hm).trans hu))
  · obtain ⟨u, hu⟩ := hE
    have hm := (h.owner_cells hzB).2 (by omega)
    rw [← hu] at hm
    exact Or.inr (hz.symm.trans ((F.boxAt_agrees_on_box x hm).trans hu))



end ContinuousRectangleTilings

end

/-!
# Actual palette clearance at coarse owner boundaries

Cut coordinates cross their displayed plane. Other bounded coordinates
lie in private lanes away from that plane. Distinct actual endpoint planes
are separated by the regulated gap, so clipping a carrier to an actual
owner leaves either contact or the prescribed medium boundary clearance.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem endpoint_gap_of_separated_plane (point center boundary radius guard gap : ℤ)
    (hp : |point - center| ≤ radius) (hs : gap < |boundary - center|)
    (hb : radius + guard ≤ gap) : guard ≤ |point - boundary| := by
  have ht := abs_sub_le boundary point center
  rw [abs_sub_comm boundary point] at ht
  omega

theorem clipped_boundary_gaps_of_endpoint_avoidance (lo hi a b guard : ℤ)
    (hl : lo = a ∨ guard ≤ |lo - a|) (hu : hi = b ∨ guard ≤ |hi - b|) :
    (max lo a = a ∨ guard ≤ max lo a - a) ∧
      (min hi b = b ∨ guard ≤ b - min hi b) := by
  constructor
  · by_cases h : lo ≤ a
    · exact Or.inl (max_eq_right h)
    · right
      rw [max_eq_left (by omega)]
      rcases hl with he | hl
      · omega
      · rw [abs_of_pos (show 0 < lo - a by omega)] at hl
        exact hl
  · by_cases h : b ≤ hi
    · exact Or.inl (min_eq_right h)
    · right
      rw [min_eq_left (by omega)]
      rcases hu with he | hu
      · omega
      · rw [abs_of_neg (by omega)] at hu
        omega

theorem centered_interval_clipped_boundary_gaps (lo hi center a b extent guard gap : ℤ)
    (htube : center - extent ≤ lo ∧ hi ≤ center + extent)
    (hcross : lo ≤ center ∧ center ≤ hi)
    (ha : a ≠ center → gap < |a - center|) (hb : b ≠ center → gap < |b - center|)
    (hbudget : extent + guard ≤ gap) :
    (max lo a = a ∨ guard ≤ max lo a - a) ∧
      (min hi b = b ∨ guard ≤ b - min hi b) := by
  have hlo : |lo - center| ≤ extent := abs_le.mpr ⟨by omega, by omega⟩
  have hhi : |hi - center| ≤ extent := abs_le.mpr ⟨by omega, by omega⟩
  constructor
  · by_cases he : a = center
    · exact Or.inl (by rw [he]; exact max_eq_right hcross.1)
    · exact (clipped_boundary_gaps_of_endpoint_avoidance lo hi a hi guard
        (Or.inr (endpoint_gap_of_separated_plane lo center a extent guard gap hlo (ha he) hbudget))
        (Or.inl rfl)).1
  · by_cases he : b = center
    · exact Or.inl (by rw [he]; exact min_eq_right hcross.2)
    · exact (clipped_boundary_gaps_of_endpoint_avoidance lo hi lo b guard
        (Or.inl rfl)
        (Or.inr (endpoint_gap_of_separated_plane hi center b extent guard gap hhi (hb he) hbudget))).2

theorem InProtectedLane.endpoint_distance {d : ℕ} {B : HalfOpenLatticeBox d} {center : Site d}
    {pitch clearance : ℕ} {slot : ℕ} {side : Bool} {i : Fin d}
    (h : InProtectedLane B center (pitch : ℤ) (clearance : ℤ) slot side i)
    (hordered : B.lower i ≤ B.upper i) :
    (clearance : ℤ) ≤ |B.lower i - center i| ∧ (clearance : ℤ) ≤ |B.upper i - center i| := by
  have hp : (0 : ℤ) ≤ pitch := Nat.cast_nonneg _
  have hc : (0 : ℤ) ≤ clearance := Nat.cast_nonneg _
  have hm : (0 : ℤ) ≤ (slot : ℤ) * pitch := mul_nonneg (Nat.cast_nonneg _) hp
  cases side <;> simp only [InProtectedLane, protectedLaneLower, Bool.false_eq_true, if_false, if_true] at h
  · constructor <;> rw [abs_of_nonpos (by nlinarith)] <;> nlinarith
  · constructor <;> rw [abs_of_nonneg (by nlinarith)] <;> nlinarith

theorem InProtectedLane.clipped_boundary_gaps {d : ℕ} {B : HalfOpenLatticeBox d} {center : Site d}
    {slots pitch clearance slot guard gap : ℕ} {side : Bool} {i : Fin d}
    (h : InProtectedLane B center (pitch : ℤ) (clearance : ℤ) slot side i) (hs : slot < slots)
    (hordered : B.lower i ≤ B.upper i) (hguard : guard ≤ clearance)
    (a b : ℤ) (ha : a ≠ center i → (gap : ℤ) < |a - center i|)
    (hb : b ≠ center i → (gap : ℤ) < |b - center i|)
    (hbudget : paletteTubeRadius slots pitch clearance + guard ≤ gap) :
    (max (B.lower i) a = a ∨ (guard : ℤ) ≤ max (B.lower i) a - a) ∧
      (min (B.upper i) b = b ∨ (guard : ℤ) ≤ b - min (B.upper i) b) := by
  have ht := h.bounded_tube hs
  have hl : |B.lower i - center i| ≤ (paletteTubeRadius slots pitch clearance : ℤ) :=
    abs_le.mpr ⟨by omega, by omega⟩
  have hu : |B.upper i - center i| ≤ (paletteTubeRadius slots pitch clearance : ℤ) :=
    abs_le.mpr ⟨by omega, by omega⟩
  have hd := h.endpoint_distance hordered
  have hg : (guard : ℤ) ≤ clearance := by exact_mod_cast hguard
  have hbudget' : (paletteTubeRadius slots pitch clearance : ℤ) + (guard : ℤ) ≤ gap := by exact_mod_cast hbudget
  apply clipped_boundary_gaps_of_endpoint_avoidance
  · by_cases he : a = center i
    · exact Or.inr (by simpa only [he] using hg.trans hd.1)
    · exact Or.inr (endpoint_gap_of_separated_plane _ _ _ _ _ _ hl (ha he) hbudget')
  · by_cases he : b = center i
    · exact Or.inr (by simpa only [he] using hg.trans hd.2)
    · exact Or.inr (endpoint_gap_of_separated_plane _ _ _ _ _ _ hu (hb he) hbudget')





theorem CoreRodPalette.cut_axis_tube {B : HalfOpenLatticeBox 4} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (h : CoreRodPalette B center extent pitch clearance slot kind) (i : Fin 4)
    (hi : kind.IsCutAxis i) : center i - extent ≤ B.lower i ∧ B.upper i ≤ center i + extent := by
  cases kind with
  | core cuts => exact h.cut_tube i hi
  | rod face run => cases hi; exact h.face_tube

theorem CoreRodPalette.free_axis_lane {B : HalfOpenLatticeBox 4} {center : Site 4}
    {extent pitch clearance : ℤ} {slot : ℕ} {kind : CoreRodPaletteKind}
    (h : CoreRodPalette B center extent pitch clearance slot kind) (i : Fin 4)
    (hb : kind.IsBoundedAxis i) (hi : ¬ kind.IsCutAxis i) :
    ∃ side, InProtectedLane B center pitch clearance slot side i := by
  cases kind with
  | core cuts => exact ⟨h.side i, h.free_lane i hi⟩
  | rod face run => exact ⟨h.side i, h.free_lane i hi hb⟩

theorem ActualProtectedPositivePacket.bounded_axis_fragment_boundary_gaps
    {nearFactor gap A R extent pitch clearance slots slot guard : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (hs : slot < slots) (hfactor : 2 * (A + R) ≤ nearFactor)
    (hguard : guard ≤ clearance) (hcut : extent + guard ≤ gap)
    (hbudget : paletteTubeRadius slots pitch clearance + guard ≤ gap)
    (hcross : ∀ k i, kind.IsCutAxis i → (T.packet.box k).lower i ≤ T.center i ∧ T.center i ≤ (T.packet.box k).upper i)
    (k : Fin T.packet.count) (owner : Site 4)
    (hne : ∃ z, z ∈ (T.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells)
    (i : Fin 4) (hi : kind.IsBoundedAxis i) :
    let fragment := literalBoxIntersection (T.packet.box k) (F.boxAt x owner)
    (fragment.lower i = (F.boxAt x owner).lower i ∨
      (guard : ℤ) ≤ fragment.lower i - (F.boxAt x owner).lower i) ∧
    (fragment.upper i = (F.boxAt x owner).upper i ∨
      (guard : ℤ) ≤ (F.boxAt x owner).upper i - fragment.upper i) := by
  obtain ⟨z, hzB, hzH⟩ := hne
  have he : F.boxAt x z = F.boxAt x owner := F.boxAt_agrees_on_box x hzH
  have howner : F.boxAt x owner ∈ nearbyAssignedBoxes F x (A + R) anchor :=
    he ▸ nearbyAssignedBoxes_mem F x (A + R) anchor z ((T.near k z hzB).mono (by nlinarith))
  have hc := actualEndpointLevels_mono_radius F x anchor (show A ≤ A + R by omega) i (T.levels i)
  have hLower : (F.boxAt x owner).lower i ∈ actualEndpointLevels F x (A + R) anchor i :=
    (mem_actualEndpointLevels F x (A + R) anchor i _).mpr ⟨_, howner, Or.inl rfl⟩
  have hUpper : (F.boxAt x owner).upper i ∈ actualEndpointLevels F x (A + R) anchor i :=
    (mem_actualEndpointLevels F x (A + R) anchor i _).mpr ⟨_, howner, Or.inr rfl⟩
  have hl : (F.boxAt x owner).lower i ≠ T.center i → (gap : ℤ) < |(F.boxAt x owner).lower i - T.center i| :=
    fun hn => actualEndpointLevels_separated F x (A + R) anchor hfactor i hLower hc hn
  have hu : (F.boxAt x owner).upper i ≠ T.center i → (gap : ℤ) < |(F.boxAt x owner).upper i - T.center i| :=
    fun hn => actualEndpointLevels_separated F x (A + R) anchor hfactor i hUpper hc hn
  by_cases hci : kind.IsCutAxis i
  · apply centered_interval_clipped_boundary_gaps _ _ _ _ _ _ _ _
      ((T.packet.palette k).cut_axis_tube i hci) (hcross k i hci) hl hu
    exact_mod_cast hcut
  · obtain ⟨side, hLane⟩ := (T.packet.palette k).free_axis_lane i hi hci
    exact hLane.clipped_boundary_gaps hs (by have hz := hzB i; omega) hguard _ _ hl hu hbudget

end ContinuousRectangleTilings

end

/-!
# Fully admissible actual compact holes

The real crossing set and regulated endpoint separation identify the
displayed cut plane. Every actual nonempty compact owner fragment then
satisfies the terminal bounded-hole predicate, including all medium gaps.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem DirectionalHoleKind.requiredGap_le_medium {movie : Fin 4}
    (kind : DirectionalHoleKind movie) {g0 G : ℕ} (hG : g0 ≤ G) (i : Fin 4) :
    kind.requiredGap g0 G i ≤ G := by
  by_cases hi : i = movie
  · simpa only [requiredGap, if_pos hi] using hG
  · simp only [requiredGap, if_neg hi]
    cases kind with
    | bounded => exact le_rfl
    | movieLong => exact le_rfl
    | baseRun axis haxis =>
      change (if i = axis then g0 else G) ≤ G
      split_ifs <;> omega





end ContinuousRectangleTilings

end

/-!
# Literal normal endpoint gaps for actual correction runs

The private compact move stays in a genuine free atom in its moving
coordinate. Actual endpoint-plane separation transfers its old padding
from that atom to every real common routing owner.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



namespace ActualPrivateCompactComponent

variable {nearFactor gap M padding extent pitch clearance componentSlot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {B : HalfOpenLatticeBox 4}





end ActualPrivateCompactComponent







theorem literalRunHoleKind_requiredGap_run (movie run : Fin 4) (g0 G : ℕ) :
    (literalRunHoleKind movie run).requiredGap g0 G run = g0 := by
  by_cases h : run = movie
  · rw [literalRunHoleKind, dif_pos h]
    simp [DirectionalHoleKind.requiredGap, h]
  · rw [literalRunHoleKind, dif_neg h]
    simp [DirectionalHoleKind.requiredGap, h]



end ContinuousRectangleTilings

end

/-!
# Directional holes for the original literal class runs

The lower normal endpoint is the bounded core's upper endpoint and the
upper normal endpoint is the assembled class endpoint. Actual source
padding therefore protects both. A positive protected face packet with
those literal endpoints inherits the complete directional hole predicate.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







theorem BoundedActualRunPacketChoice.directional_fragment_of_normal_padding_p2mProof_8a2454ef69dc
    {nearFactor gap minimum extent pitch clearance slot K slots terminal g0 B0 G : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {run : Fin 4} {start finish : ℤ} {D E : HalfOpenLatticeBox 4}
    {active : Prop} {vector : HalfOpenLatticeBox 4 → RectangleChargeRing P}
    (C : BoundedActualRunPacketChoice F x P minimum extent pitch clearance anchor slot run start finish D E active vector K)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (movie : Fin 4) (hg0 : 0 < g0) (hmin : g0 ≤ minimum)
    (hlong : (g0 : ℤ) ≤ finish - start) (hterminal : (terminal : ℤ) ∣ finish - start)
    (hpD : EndpointBoundaryPadded (D.lower run) (D.upper run) (g0 : ℤ) start ∧
      EndpointBoundaryPadded (D.lower run) (D.upper run) (g0 : ℤ) finish)
    (hpE : EndpointBoundaryPadded (E.lower run) (E.upper run) (g0 : ℤ) start ∧
      EndpointBoundaryPadded (E.lower run) (E.upper run) (g0 : ℤ) finish)
    (hB0 : 2 * extent ≤ B0) (hs : slot < slots) (hfactor : 18 ≤ nearFactor)
    (hG : g0 ≤ G) (hclear : G ≤ clearance) (hcut : extent + G ≤ gap)
    (hbudget : paletteTubeRadius slots pitch clearance + G ≤ gap)
    (k : Fin C.packet.packet.count) (owner : Site 4)
    (hne : ∃ z, z ∈ (C.packet.packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) :
    DirectionalHoleAdmissible (F.boxAt x owner)
      (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)) movie terminal g0 B0 G
      (literalRunHoleKind movie run) := by
  obtain ⟨hwidth, hbound, hrun⟩ := C.owner_fragment_widths hD hE hg0 hmin hlong k owner hne
  have hg0' : (0 : ℤ) < g0 := by exact_mod_cast hg0
  have hside : (literalRunHoleKind movie run).sideCondition terminal B0
      (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)) := by
    have hb : ∀ i ≠ run,
        (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).upper i -
          (literalBoxIntersection (C.packet.packet.box k) (F.boxAt x owner)).lower i ≤ (B0 : ℤ) := by
      intro i hi
      have hB : 2 * (extent : ℤ) ≤ B0 := by exact_mod_cast hB0
      exact (hbound i hi).trans hB
    by_cases hm : run = movie
    · rw [literalRunHoleKind, dif_pos hm]
      simpa only [hm] using hb
    · rw [literalRunHoleKind, dif_neg hm]
      exact ⟨by rwa [hrun], hb⟩
  refine ⟨?_, hwidth, hside, ?_⟩
  · intro i
    change (F.boxAt x owner).lower i ≤ max _ _ ∧ max _ _ ≤ min _ _ ∧ min _ _ ≤ (F.boxAt x owner).upper i
    have hw := hwidth i
    change (g0 : ℤ) ≤ min ((C.packet.packet.box k).upper i) ((F.boxAt x owner).upper i) -
      max ((C.packet.packet.box k).lower i) ((F.boxAt x owner).lower i) at hw
    exact ⟨le_max_right _ _, by omega, min_le_right _ _⟩
  · intro i
    by_cases hi : i = run
    · subst i
      have hpad : EndpointBoundaryPadded ((F.boxAt x owner).lower run) ((F.boxAt x owner).upper run) (g0 : ℤ) start ∧
          EndpointBoundaryPadded ((F.boxAt x owner).lower run) ((F.boxAt x owner).upper run) (g0 : ℤ) finish := by
        rcases C.fits k with hf | hf
        · rcases hf.intersecting_actual_owner hD hE owner hne with he | he
          · rwa [he]
          · rwa [he]
        · rcases hf.intersecting_actual_owner hE hD owner hne with he | he
          · rwa [he]
          · rwa [he]
      have hl := (C.literal k).1
      have hu := (C.literal k).2
      have hlo : (F.boxAt x owner).lower run ≤ (C.packet.packet.box k).lower run := by
        rcases hpad.1.1 with h | h <;> omega
      have hup : (C.packet.packet.box k).upper run ≤ (F.boxAt x owner).upper run := by
        rcases hpad.2.2 with h | h <;> omega
      change (max _ _ = _ ∨ _ ≤ max _ _ - _) ∧ (min _ _ = _ ∨ _ ≤ _ - min _ _)
      rw [max_eq_left hlo, min_eq_left hup, literalRunHoleKind_requiredGap_run]
      constructor
      · exact hpad.1.1.imp (fun h => hl.trans h) (fun h => by omega)
      · exact hpad.2.2.imp (fun h => hu.trans h) (fun h => by omega)
    · have hcross : ∀ (l : Fin C.packet.packet.count) j,
          (CoreRodPaletteKind.rod C.face run).IsCutAxis j →
          (C.packet.packet.box l).lower j ≤ C.packet.center j ∧ C.packet.center j ≤ (C.packet.packet.box l).upper j := by
        intro l j hj
        have hj' : j = C.face := hj
        subst j
        have hd := C.face_depths l
        have hapos : (0 : ℤ) ≤ minimum := Nat.cast_nonneg _
        constructor <;> omega
      have hgaps := C.packet.bounded_axis_fragment_boundary_gaps hs hfactor hclear hcut hbudget hcross k owner hne i hi
      have hreq : ((literalRunHoleKind movie run).requiredGap g0 G i : ℤ) ≤ G := by
        exact_mod_cast (literalRunHoleKind movie run).requiredGap_le_medium hG i
      exact ⟨hgaps.1.imp id (fun h => hreq.trans h), hgaps.2.imp id (fun h => hreq.trans h)⟩

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.BoundedActualRunPacketChoice.directional_fragment_of_normal_padding_p2mProof_8a2454ef69dc := @ContinuousRectangleTilings.BoundedActualRunPacketChoice.directional_fragment_of_normal_padding_p2mProof_8a2454ef69dc
