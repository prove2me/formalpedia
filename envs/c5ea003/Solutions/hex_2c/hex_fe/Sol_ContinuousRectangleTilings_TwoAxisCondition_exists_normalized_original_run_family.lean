-- Prove2me | solution 1 for ContinuousRectangleTilings.TwoAxisCondition.exists_normalized_original_run_family
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:19:45.251745+00:00
-- url     : https://prove2.me/submissions/31d7f61a-3f11-45e9-a4b8-558d63440987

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
import Definitions.hex_b1.hex_79.Def_RectangleTilingsProtectedFamilySelection
import Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_2d.hex_8d.Def_RectangleTilingsActualProtectedFamilyNormalization
import Definitions.hex_2c.hex_d8.Def_RectangleTilingsActualJointPrivateSlots
import Definitions.hex_b1.hex_30.Def_RectangleTilingsTerminalRunFragments
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_81.hex_89.Def_RectangleTilingsProtectedFamilyDirectionalSelection
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_1f.hex_7e.Def_RectangleTilingsChosenRunCandidateLabels
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_b0.hex_35.Def_RectangleTilingsActiveRunRequestIdentity
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_65.hex_f2.Def_RectangleTilingsDirectionalModuli
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_df.hex_ad.Def_RectangleTilingsRelativeRunPackets
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_52.hex_cd.Def_RectangleTilingsActualGlobalPaletteSeparation
import Definitions.hex_8e.hex_5b.Def_RectangleTilingsActualCompactSourceBounds
import Definitions.hex_8f.hex_e6.Def_RectangleTilingsActualCompactPositiveFamilies
import Theorems.hex_6b.hex_d3.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_privateRoutedEdgePalette_bound
import Theorems.hex_b8.hex_6c.Thm_ContinuousRectangleTilings_BoundedActualRunPacketChoice_directional_fragment_of_normal_padding

/-!
# Positive packet requests for actual run routing

Packet counts are fixed for a finite projected charge alphabet before lane
origins, lane gaps or literal normal lengths are selected. Physical owner
identification is certified by explicit coordinate window containment.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

























namespace CenteredPositiveRunPacket

variable {P : Finset (Box 4)} {i : Fin 4} {axes : Fin 3 ≃ Fin 3} {M a : ℕ}
  {hM : ∀ A ∈ P, ∀ j : Fin 4, (A j : ℕ) ∣ M}
  {c : RectangleChargeRing (deleteAxisPalette P i)} {origin : Site 3} {gap : ℕ}
  {start : ℤ} {L : ℕ} {hML : M ∣ L} {m : ℕ}









end CenteredPositiveRunPacket























theorem actualCarrierVector_biUnion {d nearFactor gap : ℕ} {ι : Type*} [DecidableEq ι]
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d))
    (requests : Finset ι) (region : ι → Finset (Site d))
    (hdisjoint : (requests : Set ι).PairwiseDisjoint region) (D : HalfOpenLatticeBox d) :
    actualCarrierVector F x P (requests.biUnion region) D =
      ∑ e ∈ requests, actualCarrierVector F x P (region e) D := by
  classical
  have he : actualCarrierFragment F x (requests.biUnion region) D =
      requests.biUnion (fun e => actualCarrierFragment F x (region e) D) := by
    ext u
    simp only [actualCarrierFragment, Finset.mem_filter, Finset.mem_biUnion]
    aesop
  have hd : (requests : Set ι).PairwiseDisjoint (fun e => actualCarrierFragment F x (region e) D) := by
    intro e he f hf hne
    exact (hdisjoint he hf hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold actualCarrierVector
  rw [he]
  unfold finiteRegionCharge
  exact Finset.sum_biUnion hd























end ContinuousRectangleTilings

end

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













namespace RelativeProtectedPacket

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}







end RelativeProtectedPacket



theorem ActualProtectedPositivePacket.normalizeProtected_region
    {nearFactor gap A R extent pitch clearance slot : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {anchor : Site 4} {kind : CoreRodPaletteKind}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance anchor slot kind)
    (movie : Fin 4) (holeKind : Fin T.packet.count → DirectionalHoleKind movie) (margin : ℕ)
    (hsep : Pairwise fun k l => (T.packet.box k).SeparatedBy (T.packet.box l) (margin : ℤ)) :
    (T.normalizeProtected movie holeKind margin hsep).positiveRegion.atAnchor anchor = T.region := by
  change (T.packet.translate (-anchor)).region.image (fun z => anchor + z) = T.region
  rw [ProtectedPositivePacket.translate_region, siteImage_translate_add, add_neg_cancel]
  simp [ActualProtectedPositivePacket.region]

end ContinuousRectangleTilings

end

/-!
# Coherent selection of complete protected packet families

All packet boxes, private slots, kinds, internal guards and hole labels are
selected together. Matching actual finite charts transports the physical
endpoint tests and the complete owner vector, so validity congruence is proved.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical



namespace RelativeProtectedPacketFamily

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}









theorem atAnchor_region (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (p : Site 4) :
    T.positiveRegion.atAnchor p = T.packets.biUnion (fun U => U.positiveRegion.atAnchor p) := by
  change (T.packets.biUnion (fun U => U.positiveRegion.region)).image (fun z => p + z) = _
  rw [Finset.biUnion_image]
  rfl

end RelativeProtectedPacketFamily



end ContinuousRectangleTilings

end

/-!
# Normalize genuinely constructed actual positive packet families

The complete physical family is normalized at once. Its actual endpoint
witnesses, full charge vector, carrier count and literal directional
owner fragments become certificates for finite-chart selection.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap A R extent pitch clearance margin : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {p : Site 4} {ι : Type*} [Fintype ι] {slot : ι → ℕ} {kind : ι → CoreRodPaletteKind}
    (packet : ∀ r, ActualProtectedPositivePacket F x P A R extent pitch clearance p (slot r) (kind r))
    (movie : Fin 4) (holeKind : ∀ r, Fin (packet r).packet.count → DirectionalHoleKind movie)
    (hinternal : ∀ r, Pairwise fun k l => ((packet r).packet.box k).SeparatedBy ((packet r).packet.box l) (margin : ℤ))







variable (hdisjoint : Pairwise fun r s => Disjoint (packet r).region (packet s).region)

theorem normalizeActualProtectedFamily_atAnchor :
    (normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).positiveRegion.atAnchor p =
      Finset.univ.biUnion (fun r : ι => (packet r).region) := by
  rw [RelativeProtectedPacketFamily.atAnchor_region]
  ext z
  simp only [normalizeActualProtectedFamily, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨U, ⟨r, rfl⟩, hz⟩
    exact ⟨r, by simpa only [normalizedActualPacket, ActualProtectedPositivePacket.normalizeProtected_region] using hz⟩
  · rintro ⟨r, hz⟩
    refine ⟨normalizedActualPacket packet movie holeKind hinternal r, ⟨r, rfl⟩, ?_⟩
    simpa only [normalizedActualPacket, ActualProtectedPositivePacket.normalizeProtected_region] using hz

theorem normalizeActualProtectedFamily_centers :
    ∀ center ∈ (normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).centers, ∀ i,
      p i + center i ∈ actualEndpointLevels F x A p i := by
  intro center hc i
  obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hU
  change p i + (-p + (packet r).center) i ∈ actualEndpointLevels F x A p i
  simpa only [Pi.add_apply, Pi.neg_apply, add_neg_cancel_left] using (packet r).levels i

theorem normalizeActualProtectedFamily_count (hslot : Function.Injective slot) :
    (normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).carrierCount =
      ∑ r : ι, (packet r).packet.count := by
  have hi : Function.Injective (normalizedActualPacket packet movie holeKind hinternal) := by
    intro r s he
    exact hslot (congrArg RelativeProtectedPacket.slot he)
  unfold RelativeProtectedPacketFamily.carrierCount normalizeActualProtectedFamily
  rw [Finset.sum_image (fun r _ s _ he => hi he)]
  rfl

theorem normalizeActualProtectedFamily_vector (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P
      ((normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).positiveRegion.atAnchor p) H =
        ∑ r : ι, actualCarrierVector F x P (packet r).region H := by
  rw [normalizeActualProtectedFamily_atAnchor]
  exact actualCarrierVector_biUnion F x P Finset.univ _ (fun _ _ _ _ hne => hdisjoint hne) H

theorem normalizeActualProtectedFamily_directional {M g0 B0 G : ℕ}
    (hadmissible : ∀ r k owner,
      (∃ z, z ∈ ((packet r).packet.box k).cells ∧ z ∈ (F.boxAt x owner).cells) →
      DirectionalHoleAdmissible (F.boxAt x owner)
        (literalBoxIntersection ((packet r).packet.box k) (F.boxAt x owner)) movie M g0 B0 G (holeKind r k)) :
    (normalizeActualProtectedFamily packet movie holeKind hinternal hdisjoint).PhysicalDirectional F x p M g0 B0 G := by
  intro U hU k owner hne
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hU
  have hbox : ((normalizedActualPacket packet movie holeKind hinternal r).geometry.box k).translate p =
      (packet r).packet.box k := by
    change (((packet r).packet.box k).translate (-p)).translate p = _
    rw [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero]
  change DirectionalHoleAdmissible (F.boxAt x owner)
    (literalBoxIntersection (((normalizedActualPacket packet movie holeKind hinternal r).geometry.box k).translate p)
      (F.boxAt x owner)) movie M g0 B0 G (holeKind r k)
  rw [hbox] at hne ⊢
  exact hadmissible r k owner hne

end

end ContinuousRectangleTilings

end

/-!
# Actual owner geometry of original run requests

Both face owners are in the radius-three chart of the negative owner's
lower corner. Every bottom-slice owner is in the core-origin endpoint atlas
when the bounded core fits that radius. This transfers the proved source
endpoint avoidance into literal normal boundary padding of route owners.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem ordered_transverse_face_owners_near_negative_lower
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {run : Fin 4} {D E : HalfOpenLatticeBox 4}
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (hface : OrderedTransverseFace run D E) :
    D ∈ nearbyAssignedBoxes F x 3 D.lower ∧ E ∈ nearbyAssignedBoxes F x 3 D.lower := by
  obtain ⟨u, hu⟩ := hD
  obtain ⟨v, hv⟩ := hE
  have hDw (i : Fin 4) : D.upper i - D.lower i ≤ 3 * (F.scale : ℤ) := by
    simpa only [hu] using (F.boxAt_width x u i).2
  have hEp (i : Fin 4) : E.lower i < E.upper i := by
    have hw := (F.boxAt_width x v i).1
    rw [hv] at hw
    have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _
    omega
  have hDm : D ∈ nearbyAssignedBoxes F x 3 D.lower := by
    have href := assignedBox_lower_reference F x ⟨u, hu⟩
    have hm := nearbyAssignedBoxes_mem F x 3 D.lower D.lower (CoordinateDistLE.refl _ _)
    rw [href] at hm
    exact hm
  obtain ⟨face, _, hplane, htan⟩ := hface
  let z : Site 4 := Function.update (fun i => max (D.lower i) (E.lower i)) face (E.lower face)
  have hzE : z ∈ E.cells := by
    intro i
    by_cases hi : i = face
    · subst i
      exact ⟨by simpa only [z, Function.update_self] using (le_rfl : E.lower face ≤ E.lower face),
        by simpa only [z, Function.update_self] using hEp face⟩
    · have ht := htan i hi
      simp only [z, Function.update_of_ne hi]
      exact ⟨le_max_right _ _, lt_of_lt_of_le ht (min_le_right _ _)⟩
  have hnear : CoordinateDistLE (3 * F.scale) z D.lower := by
    intro i
    have hw := hDw i
    have hDp : D.lower i < D.upper i := by
      have hp := (F.boxAt_width x u i).1
      rw [hu] at hp
      have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _
      omega
    rw [abs_le]
    by_cases hi : i = face
    · subst i
      simp only [z, Function.update_self, Nat.cast_mul, Nat.cast_ofNat]
      constructor <;> omega
    · have ht := htan i hi
      have hl := le_max_left (D.lower i) (E.lower i)
      have hh : max (D.lower i) (E.lower i) < D.upper i := lt_of_lt_of_le ht (min_le_left _ _)
      simp only [z, Function.update_of_ne hi, Nat.cast_mul, Nat.cast_ofNat]
      constructor <;> omega
  have hEz : F.boxAt x z = E := by
    rw [← hv] at hzE
    exact (F.boxAt_agrees_on_box x hzE).trans hv
  exact ⟨hDm, hEz ▸ nearbyAssignedBoxes_mem F x 3 D.lower z hnear⟩

theorem negative_owner_face_owners_in_chart_three
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {run : Fin 4} {D E : HalfOpenLatticeBox 4} (p : Site 4)
    (hD : ∃ u, F.boxAt x u = D) (hE : ∃ u, F.boxAt x u = E)
    (hnegative : NegativeOwnerAtZero run (D.translate (-p)) (E.translate (-p))) :
    D ∈ nearbyAssignedBoxes F x 3 p ∧ E ∈ nearbyAssignedBoxes F x 3 p := by
  rcases hnegative.anchor_cases p with ⟨hp, hface⟩ | ⟨hp, hface⟩
  · rw [hp]
    exact ordered_transverse_face_owners_near_negative_lower F x hD hE hface
  · rw [hp]
    exact (ordered_transverse_face_owners_near_negative_lower F x hE hD hface).symm







end ContinuousRectangleTilings

end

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

namespace ContinuousRectangleTilings

open scoped BigOperators Classical





theorem TwoAxisCondition.exists_normalized_original_run_family_p2mProof_5eaea0163ec7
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
              (fun R hR => hM R hR run) (B.lower run) L hL c) := by
  have hMpos : 0 < augmentedRoutingPeriod g0 terminal := Nat.mul_pos hg0 ht
  obtain ⟨K, gen⟩ := hP.exists_privateRoutedEdgePalette_bound run (augmentedRoutingPeriod g0 terminal)
    a hMpos (lt_of_lt_of_le hg0 ha) haM hM W
  refine ⟨K, ?_⟩
  intro nf gap slots pitch clearance G extent B0 F x p B V _ owner route D E hDE hnegative c hc hnc
    L hL hLpos hend slot hfactor hextent hsmall hroom hpitch hB0 hG hclear hcut hgap hpD hpE movie
  have hheight : B.lower run < B.upper run := by
    rw [hend]
    exact lt_add_of_pos_right _ (by exact_mod_cast hLpos)
  obtain ⟨_, u, _, v, _, _, hu, hv⟩ := route.adjacent D E hDE (B.lower run) le_rfl hheight
  have hD : ∃ u, F.boxAt x u = owner D := ⟨u, hu⟩
  have hE : ∃ u, F.boxAt x u = owner E := ⟨v, hv⟩
  have howners := negative_owner_face_owners_in_chart_three F x p hD hE hnegative
  have hnear : 1 ≤ nf * F.scale := by have hs := F.scale_pos; nlinarith
  obtain ⟨face, hface, raw, hcount, hliteral, hwidth, hdepth, hfits, hinternal, hcharge⟩ :=
    gen F x p B owner route D E hDE howners.1 howners.2 c hc hnc L hL hLpos hend hnear hsmall hroom hpitch slot
  let vector := fun H => faceOwnerCharge (owner E) (owner D) H
    (projectedRunChargeMap P run (augmentedRoutingPeriod g0 terminal) (fun R hR => hM R hR run) (B.lower run) L hL c)
  let choice : BoundedActualRunPacketChoice F x P a (a * augmentedRoutingPeriod g0 terminal) pitch clearance
      p slot.val run (B.lower run) (B.upper run) (owner D) (owner E) True vector K := {
    face := face
    face_ne := hface
    packet := raw
    count_le := hcount
    literal := fun k => ⟨(hliteral k).1, (hliteral k).2.trans hend.symm⟩
    transverse_width := hwidth
    face_depths := hdepth
    fits := hfits
    internal_margin := G
    internal_separated := hinternal
    inactive_empty := fun hn => False.elim (hn trivial)
    charge := hcharge }
  let packet (_u : Unit) : ActualProtectedPositivePacket F x P 8 11 extent pitch clearance p slot.val (.rod face run) :=
    (raw.enlarge_neighborhood (A' := 8) (R' := 11) (by decide) (by decide)).enlarge_extent hextent
  let kind (_u : Unit) (_k : Fin (packet ()).packet.count) : DirectionalHoleKind movie := literalRunHoleKind movie run
  have hsep (_u : Unit) : Pairwise fun k l =>
      ((packet ()).packet.box k).SeparatedBy ((packet ()).packet.box l) (G : ℤ) := hinternal
  have hd : Pairwise fun u v : Unit => Disjoint (packet u).region (packet v).region := by
    intro u v hne
    exact False.elim (hne (Subsingleton.elim _ _))
  let T := normalizeActualProtectedFamily packet movie kind hsep hd
  refine ⟨T, ?_, normalizeActualProtectedFamily_centers packet movie kind hsep hd, ?_, ?_, ?_, ?_⟩
  · rw [normalizeActualProtectedFamily_count packet movie kind hsep hd (by intro u v _; exact Subsingleton.elim _ _)]
    simpa only [Fintype.sum_unique] using hcount
  · intro U hU
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU
    exact ⟨trivial, rfl, rfl⟩
  · intro U hU V hV _
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hU
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hV
    exact congrArg (normalizedActualPacket packet movie kind hsep) (Subsingleton.elim u v)
  · have hMle : g0 ≤ augmentedRoutingPeriod g0 terminal := by
      unfold augmentedRoutingPeriod
      nlinarith
    have hlongNat := hMle.trans (Nat.le_of_dvd hLpos hL)
    have hlong : (g0 : ℤ) ≤ B.upper run - B.lower run := by
      have hn : (g0 : ℤ) ≤ L := by exact_mod_cast hlongNat
      rw [hend]
      omega
    have hterminal : (terminal : ℤ) ∣ B.upper run - B.lower run := by
      rw [hend, add_sub_cancel_left]
      exact_mod_cast (dvd_mul_left terminal g0).trans hL
    apply normalizeActualProtectedFamily_directional packet movie kind hsep hd
    intro _ k ownerRef hne
    exact choice.directional_fragment_of_normal_padding hD hE movie hg0 ha hlong hterminal hpD hpE hB0
      slot.isLt hfactor hG hclear hcut hgap k ownerRef hne
  · intro H
    rw [normalizeActualProtectedFamily_vector packet movie kind hsep hd]
    simpa only [Fintype.sum_unique] using hcharge H

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.TwoAxisCondition.exists_normalized_original_run_family_p2mProof_5eaea0163ec7 := @ContinuousRectangleTilings.TwoAxisCondition.exists_normalized_original_run_family_p2mProof_5eaea0163ec7
