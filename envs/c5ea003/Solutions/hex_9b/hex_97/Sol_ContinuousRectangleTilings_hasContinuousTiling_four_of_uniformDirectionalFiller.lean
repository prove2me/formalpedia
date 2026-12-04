-- Prove2me | solution 1 for ContinuousRectangleTilings.hasContinuousTiling_four_of_uniformDirectionalFiller
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:26:00.992484+00:00
-- url     : https://prove2.me/submissions/c9f547e5-bd33-4426-91e9-d1662ea50550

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
import Definitions.hex_4a.hex_15.Def_RectangleTilingsActualNumericalAssembly
import Definitions.hex_d1.hex_20.Def_RectangleTilingsWholeClassLocalCodes
import Definitions.hex_8b.hex_b7.Def_RectangleTilingsRunMetadataTransport
import Definitions.hex_2d.hex_e9.Def_RectangleTilingsCoherentPositivePaletteSelection
import Definitions.hex_df.hex_ad.Def_RectangleTilingsRelativeRunPackets
import Definitions.hex_85.hex_2e.Def_RectangleTilingsActualSourceCurrentKeys
import Definitions.hex_5a.hex_b5.Def_RectangleTilingsJointPaletteLocalCodes
import Definitions.hex_57.hex_6b.Def_RectangleTilingsActualPacketColorKeys
import Definitions.hex_06.hex_19.Def_RectangleTilingsActualFamilyEndpointPadding
import Definitions.hex_c8.hex_fd.Def_RectangleTilingsMacroFatness
import Definitions.hex_d3.hex_fd.Def_RectangleTilingsActualSelectedCorePadding
import Definitions.hex_c0.hex_c7.Def_RectangleTilingsActualOrthantAggregation
import Definitions.hex_9d.hex_fe.Def_RectangleTilingsActualRequestWindows
import Definitions.hex_8e.hex_5b.Def_RectangleTilingsActualCompactSourceBounds
import Definitions.hex_66.hex_35.Def_RectangleTilingsChosenCompactRequests
import Definitions.hex_e2.hex_a3.Def_RectangleTilingsActualJointRequestFamilies
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Definitions.hex_2c.hex_63.Def_RectangleTilingsProtectedFamilyMerging
import Definitions.hex_52.hex_ca.Def_RectangleTilingsActualSourcePacketBudget
import Definitions.hex_47.hex_55.Def_RectangleTilingsActualCarrierClasses
import Definitions.hex_e3.hex_96.Def_RectangleTilingsActualMarkProfiles
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_5e.hex_d4.Def_RectangleTilingsActualRunRequests
import Definitions.hex_3a.hex_1b.Def_RectangleTilingsActualCompactRequests
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_ea.hex_9d.Def_RectangleTilingsRequestColoring
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_d2.hex_a3.Def_RectangleTilingsActualSourceColoring
import Definitions.hex_d0.hex_81.Def_RectangleTilingsSelectedCompleteEdgeCurrent
import Definitions.hex_5e.hex_6c.Def_RectangleTilingsActualRequestCurrent
import Definitions.hex_2c.hex_d8.Def_RectangleTilingsActualJointPrivateSlots
import Definitions.hex_47.hex_6e.Def_RectangleTilingsCompactSourceTargets
import Definitions.hex_9e.hex_f8.Def_RectangleTilingsOriginalRunSourceTargets
import Definitions.hex_d6.hex_d8.Def_RectangleTilingsActualSelectedClassCatalogue
import Definitions.hex_98.hex_77.Def_RectangleTilingsActualSelectedEdgeCatalogue
import Definitions.hex_1b.hex_3c.Def_RectangleTilingsAnnihilator
import Definitions.hex_65.hex_b8.Def_RectangleTilingsReindex
import Definitions.hex_b8.hex_f8.Def_RectangleTilingsRunCompression
import Definitions.hex_7f.hex_bf.Def_RectangleTilingsRunGeometry
import Definitions.hex_8d.hex_f5.Def_RectangleTilingsAnchorClasses
import Definitions.hex_7f.hex_33.Def_RectangleTilingsJointAnchorClasses
import Definitions.hex_07.hex_1a.Def_RectangleTilingsRepresentativeMacroCurrent
import Definitions.hex_9f.hex_59.Def_RectangleTilingsOwnerCatalogueMacroCurrent
import Definitions.hex_4d.hex_1e.Def_RectangleTilingsMacroGrid
import Definitions.hex_c5.hex_06.Def_RectangleTilingsTaggedMacroCurrent
import Definitions.hex_32.hex_d6.Def_RectangleTilingsSelectedActualMacroCurrent
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_d4.hex_87.Def_RectangleTilingsSliceFaceRouting
import Definitions.hex_8a.hex_d1.Def_RectangleTilingsCoherentRunCompression
import Definitions.hex_9d.hex_d3.Def_RectangleTilingsChosenClassRunPackets
import Definitions.hex_a5.hex_5f.Def_RectangleTilingsChosenRunVector
import Definitions.hex_16.hex_9e.Def_RectangleTilingsDirectionalFillerInterface
import Definitions.hex_16.hex_99.Def_RectangleTilingsPaletteBoundaryGaps
import Definitions.hex_a4.hex_0c.Def_RectangleTilingsProtectedFamilyResiduals
import Definitions.hex_6e.hex_13.Def_RectangleTilingsAssembly
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_0e.hex_23.Def_RectangleTilingsPositiveOverlay
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_e3.hex_e1.Def_RectangleTilingsLaneSeparation
import Definitions.hex_52.hex_cd.Def_RectangleTilingsActualGlobalPaletteSeparation
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_b1.hex_79.Def_RectangleTilingsProtectedFamilySelection
import Definitions.hex_ff.hex_b6.Def_RectangleTilingsActualPacketResiduals
import Definitions.hex_3e.hex_bb.Def_RectangleTilingsProtectedFamilyOwnerWindows
import Definitions.hex_e0.hex_c2.Def_RectangleTilingsPositiveRunRouting
import Definitions.hex_9a.hex_07.Def_RectangleTilingsRelativeProtectedPackets
import Definitions.hex_81.hex_89.Def_RectangleTilingsProtectedFamilyDirectionalSelection
import Definitions.hex_3f.hex_b1.Def_RectangleTilingsRunRequestTransport
import Definitions.hex_f6.hex_6e.Def_RectangleTilingsChosenActiveRunRequests
import Definitions.hex_65.hex_f2.Def_RectangleTilingsDirectionalModuli
import Definitions.hex_d3.hex_57.Def_RectangleTilingsMacroMerging
import Definitions.hex_a5.hex_45.Def_RectangleTilingsMacroFaceWitnesses
import Definitions.hex_7e.hex_5b.Def_RectangleTilingsMacroWeights
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_9e.hex_54.Def_RectangleTilingsCoarseChartPacking
import Definitions.hex_76.hex_54.Def_RectangleTilingsWholeClassRunTuples
import Definitions.hex_96.hex_ca.Def_RectangleTilingsActualWholeClassSelection
import Definitions.hex_aa.hex_26.Def_RectangleTilingsProtectedPositiveUnion
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_3c.hex_54.Def_RectangleTilingsPuncturedBackground
import Definitions.hex_c5.hex_dc.Def_RectangleTilingsProjectedChargeLift
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_2c.hex_29.Def_RectangleTilingsDirectionalResidualTranslation
import Definitions.hex_1f.hex_7e.Def_RectangleTilingsChosenRunCandidateLabels
import Definitions.hex_e1.hex_01.Def_RectangleTilingsRunRequestEdgeEquiv
import Definitions.hex_db.hex_d4.Def_RectangleTilingsCompactRequestClassEquiv
import Definitions.hex_b9.hex_01.Def_RectangleTilingsFiniteGraphRoutingCatalogue
import Definitions.hex_3a.hex_a8.Def_RectangleTilingsPositiveRunPlacement
import Definitions.hex_e0.hex_0c.Def_RectangleTilingsRelativeRunRouting
import Definitions.hex_30.hex_6b.Def_RectangleTilingsCoherentRunTemplates
import Definitions.hex_15.hex_90.Def_RectangleTilingsProjectedSliceBalance
import Definitions.hex_ca.hex_b1.Def_RectangleTilingsProjectedPositiveLift
import Definitions.hex_b6.hex_21.Def_RectangleTilingsActualAlignedFiberTransport
import Definitions.hex_54.hex_d6.Def_RectangleTilingsFaceChargeGenerators
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_a8.hex_29.Def_RectangleTilingsRunRequestIdentity
import Definitions.hex_b0.hex_35.Def_RectangleTilingsActiveRunRequestIdentity
import Definitions.hex_66.hex_1b.Def_RectangleTilingsTaggedRunOverlay
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_eb.hex_fc.Def_RectangleTilingsCompactPacketReduction
import Theorems.hex_1a.hex_40.Thm_ContinuousRectangleTilings_exists_regulatedFaceFamily
import Theorems.hex_84.hex_0c.Thm_ContinuousRectangleTilings_exists_directionalResidualCertificate_of_balanced_holes
import Theorems.hex_7c.hex_c2.Thm_ContinuousRectangleTilings_hasContinuousTiling_of_residual_fillings
import Theorems.hex_3c.hex_6f.Thm_ContinuousRectangleTilings_exists_actual_original_run_request_family
import Theorems.hex_3c.hex_40.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_normalized_compact_array_family
import Theorems.hex_c5.hex_b5.Thm_ContinuousRectangleTilings_exists_actualSignedCompactReplacementFamily

/-!
# Separated and syndetic lattice markers

Specialization of clopen markers to the integer coordinate cube. Coordinate
distance is the sup-distance convention: every coordinate difference is at
most the displayed radius. The marker configuration uses `shiftFree (-u)` at
site `u`, matching the manuscript's action `x(u - g)`.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open Set TopologicalSpace Topology







theorem neg_mem_latticeCube {d R : ℕ} {g : Site d} (hg : g ∈ latticeCube d R) :
    -g ∈ latticeCube d R := by
  simpa only [mem_latticeCube, Pi.neg_apply, abs_neg] using hg































end ContinuousRectangleTilings

end

set_option autoImplicit false

namespace ContinuousRectangleTilings

variable {m n : ℕ}







































/-- Any two distinct coordinate directions can be moved to the first two axes. -/
theorem exists_two_axis_reindex {d : ℕ} (i j : Fin d) (hij : i ≠ j) :
    ∃ e : Fin (2 + (d - 2)) ≃ Fin d,
      e ((0 : Fin 2).castAdd (d - 2)) = i ∧
      e ((1 : Fin 2).castAdd (d - 2)) = j := by
  classical
  have hd : 2 ≤ d := by
    by_contra h
    have hi : i.val = 0 := by omega
    have hj : j.val = 0 := by omega
    exact hij (Fin.ext (hi.trans hj.symm))
  let f : Fin 2 → Fin d := fun a => ⟨a.val, lt_of_lt_of_le a.isLt hd⟩
  let g : Fin 2 → Fin d := ![i, j]
  have hf : Function.Injective f := by
    intro a b h
    exact Fin.ext (congrArg (fun z : Fin d => z.val) h)
  have hg : Function.Injective g := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [g]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  have hdim : 2 + (d - 2) = d := by omega
  let e : Fin (2 + (d - 2)) ≃ Fin d := (finCongr hdim).trans σ
  refine ⟨e, ?_, ?_⟩
  · change σ ((finCongr hdim) ((0 : Fin 2).castAdd (d - 2))) = i
    have hc : (finCongr hdim) ((0 : Fin 2).castAdd (d - 2)) = f 0 := by
      apply Fin.ext
      rfl
    rw [hc]
    exact hσ 0
  · change σ ((finCongr hdim) ((1 : Fin 2).castAdd (d - 2))) = j
    have hc : (finCongr hdim) ((1 : Fin 2).castAdd (d - 2)) = f 1 := by
      apply Fin.ext
      rfl
    rw [hc]
    exact hσ 1



end ContinuousRectangleTilings

/-!
# Scale-independent coefficients for the macro alphabet

Each side of an original box is multiplied independently by `a` or `b`.
The two coefficients 2 and -1 implement `2*a-b=1`. Taking their products
gives coefficients for all variants, independent of the scale. Integer
Bezout coefficients for the original volumes then give total weight one.
This is the arithmetic identity in Section 3 of the archived global D4
construction; the identity itself holds in every dimension.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators



theorem VolumeGCDOne.exists_integer_volume_weights {d : ℕ}
    {palette : Finset (Box d)} (hV : VolumeGCDOne palette) :
    ∃ c : Box d → ℤ, ∑ R ∈ palette, c R * (volume R : ℤ) = 1 := by
  obtain ⟨c, hc⟩ := finset_nat_gcd_bezout palette volume
  refine ⟨c, ?_⟩
  simpa only [show palette.gcd volume = 1 from hV, Nat.cast_one] using hc















theorem volume_expandedBox {d : ℕ} (a b : ℕ+) (R : Box d) (e : MacroVariant d) :
    (volume (expandedBox a b R e) : ℤ) =
      (volume R : ℤ) * ∏ i : Fin d, (macroSideScale a b (e i) : ℤ) := by
  simp only [volume, expandedBox, PNat.mul_coe, Nat.cast_prod, Nat.cast_mul,
    Finset.prod_mul_distrib]
  ring

theorem sum_weighted_expanded_volumes {d : ℕ} (a b : ℕ+) (R : Box d) :
    (∑ e : MacroVariant d, macroVariantWeight e * (volume (expandedBox a b R e) : ℤ)) =
      (volume R : ℤ) * (2 * (a : ℤ) - (b : ℤ)) ^ d := by
  have hterm : ∀ e : MacroVariant d,
      macroVariantWeight e * (volume (expandedBox a b R e) : ℤ) =
        (volume R : ℤ) * ∏ i : Fin d,
          (if e i then (-1 : ℤ) else 2) * (macroSideScale a b (e i) : ℤ) := by
    intro e
    rw [volume_expandedBox, Finset.prod_mul_distrib]
    unfold macroVariantWeight
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  have hprod := Fintype.prod_sum (fun (_i : Fin d) (e : Bool) =>
    (if e then (-1 : ℤ) else 2) * (macroSideScale a b e : ℤ))
  rw [← hprod]
  simp [macroSideScale, sub_eq_add_neg, add_comm]

theorem sum_weighted_expanded_volumes_eq {d : ℕ} (a b : ℕ+)
    (hab : 2 * (a : ℤ) - (b : ℤ) = 1) (R : Box d) :
    (∑ e : MacroVariant d, macroVariantWeight e * (volume (expandedBox a b R e) : ℤ)) =
      (volume R : ℤ) := by
  rw [sum_weighted_expanded_volumes, hab, one_pow, mul_one]



theorem macroAlternateScale_relation (a : ℕ+) :
    2 * (a : ℤ) - (macroAlternateScale a : ℤ) = 1 := by
  have ha : 0 < (a : ℕ) := a.property
  have hb : (macroAlternateScale a : ℕ) = 2 * (a : ℕ) - 1 := rfl
  have h : (macroAlternateScale a : ℕ) + 1 = 2 * (a : ℕ) := by omega
  have hz : 2 * (a : ℤ) = (macroAlternateScale a : ℤ) + 1 := by
    exact_mod_cast h.symm
  omega

/-- A fixed original Bezout vector gives a fixed coefficient for every variant.
The same vector works simultaneously for every allowed pair of macro scales. -/
theorem VolumeGCDOne.exists_uniform_macro_weights {d : ℕ}
    {palette : Finset (Box d)} (hV : VolumeGCDOne palette) :
    ∃ c : Box d → ℤ,
      (∑ R ∈ palette, c R * (volume R : ℤ) = 1) ∧
      ∀ a b : ℕ+, 2 * (a : ℤ) - (b : ℤ) = 1 →
        (∑ R ∈ palette, ∑ e : MacroVariant d,
          (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1 := by
  obtain ⟨c, hc⟩ := hV.exists_integer_volume_weights
  refine ⟨c, hc, ?_⟩
  intro a b hab
  calc
    _ = ∑ R ∈ palette, c R * (∑ e : MacroVariant d,
        macroVariantWeight e * (volume (expandedBox a b R e) : ℤ)) := by
      apply Finset.sum_congr rfl
      intro R _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      ring
    _ = 1 := by simpa only [sum_weighted_expanded_volumes_eq a b hab] using hc

theorem VolumeGCDOne.exists_canonical_macro_weights {d : ℕ}
    {palette : Finset (Box d)} (hV : VolumeGCDOne palette) :
    ∃ c : Box d → ℤ, ∀ a : ℕ+,
      (∑ R ∈ palette, ∑ e : MacroVariant d,
        (c R * macroVariantWeight e) *
          (volume (expandedBox a (macroAlternateScale a) R e) : ℤ)) = 1 := by
  obtain ⟨c, _, hc⟩ := hV.exists_uniform_macro_weights
  exact ⟨c, fun a => hc a (macroAlternateScale a) (macroAlternateScale_relation a)⟩











end ContinuousRectangleTilings

/-!
# Exact periodic grid partitions and their signed all-phase covering

Integer Euclidean division supplies a unique grid cell and offset at every
lattice site. Every phase is an exact partition. Summing the fixed macro
coefficients over all phases therefore has pointwise multiplicity one.
No merging or fatness claim is made here.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators















theorem periodicGrid_phase_count {d : ℕ} (R : Box d) :
    Fintype.card (Offset R) = volume R := by
  simp [Offset, volume, Fintype.card_pi]





end ContinuousRectangleTilings

end

/-!
# Charge factors with two complementary axes

The two-axis condition makes the factors from the complementary axes
generate the unit ideal. The product of the common-length factors on the
remaining axes kills these generators, since each original tile has zero charge.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators









/-- The product of the two common-length side factors vanishes in the
four-dimensional charge quotient. The axis order lists the two factors
first and their complementary axes last. -/
theorem TwoAxisCondition.twoAxisCharge_eq_zero {palette : Finset (Box 4)}
    (hP : TwoAxisCondition palette) (axes : Fin 4 ≃ Fin 4) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ i : Fin 4, (R i : ℕ) ∣ M) :
    geometricFactor (chargeCoordinate palette (axes 0) : RectangleChargeRing palette) M *
    geometricFactor (chargeCoordinate palette (axes 1) : RectangleChargeRing palette) M = 0 := by
  have h := hP.complementaryTwoAxisCharge_eq_zero (n := 2) axes M hM
  rw [Fin.prod_univ_two] at h
  exact h

end ContinuousRectangleTilings

/-!
# Algebraic compression of rectangular runs

Contiguous interval sums compress exactly, without a coprimality condition.
Pairwise annihilation removes every product term containing two long runs.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators





/-- The common-length factors annihilate on any two distinct axes in dimension four. -/
theorem TwoAxisCondition.twoAxisCharge_eq_zero_of_ne {palette : Finset (Box 4)}
    (hP : TwoAxisCondition palette) (i j : Fin 4) (hij : i ≠ j) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ k : Fin 4, (R k : ℕ) ∣ M) :
    geometricFactor (chargeCoordinate palette i : RectangleChargeRing palette) M *
      geometricFactor (chargeCoordinate palette j : RectangleChargeRing palette) M = 0 := by
  obtain ⟨e, he0, he1⟩ := exists_two_axis_reindex i j hij
  change e (0 : Fin 4) = i at he0
  change e (1 : Fin 4) = j at he1
  simpa only [he0, he1] using hP.twoAxisCharge_eq_zero e M hM







end ContinuousRectangleTilings

/-!
# Geometric core and run decomposition

Each axis is cut at a bounded residue-core endpoint. The resulting 2^d
half-open boxes form an actual disjoint partition, including empty pieces.
In dimension four all pieces with two M-divisible tail axes have zero
charge under P. The surviving pieces are the bounded core and literal
single-axis rods, at their exact translated positions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators



















theorem exists_runGeometryPiece {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ)
    {u : Site d} (hu : u ∈ (runGeometryBox anchor (fun i => r i + tail i)).cells) :
    ∃ e : MacroVariant d, u ∈ (runGeometryPiece anchor r tail e).cells := by
  classical
  let e : MacroVariant d := fun i => decide (anchor i + (r i : ℤ) ≤ u i)
  refine ⟨e, ?_⟩
  intro i
  have hi := hu i
  by_cases hcut : anchor i + (r i : ℤ) ≤ u i
  · simp [runGeometryPiece, runGeometryBox, runPieceAnchor, runPieceSides, e, hcut,
      Nat.cast_add] at hi ⊢
    omega
  · simp [runGeometryPiece, runGeometryBox, runPieceAnchor, runPieceSides, e, hcut,
      Nat.cast_add] at hi ⊢
    omega

theorem runGeometryPiece_unique {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ)
    {e f : MacroVariant d} {u : Site d}
    (he : u ∈ (runGeometryPiece anchor r tail e).cells)
    (hf : u ∈ (runGeometryPiece anchor r tail f).cells) : e = f := by
  funext i
  have hei := he i
  have hfi := hf i
  cases he' : e i <;> cases hf' : f i <;> try rfl
  all_goals
    simp [runGeometryPiece, runGeometryBox, runPieceAnchor, runPieceSides, he', hf'] at hei hfi
    omega



theorem runGeometryCells_partition {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ) :
    Finset.univ.biUnion (fun e : MacroVariant d => runGeometryCells (runGeometryPiece anchor r tail e)) =
      runGeometryCells (runGeometryBox anchor (fun i => r i + tail i)) := by
  classical
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_runGeometryCells]
  exact ⟨fun ⟨e, he⟩ => runGeometryPiece_subset anchor r tail e he,
    exists_runGeometryPiece anchor r tail⟩

theorem runGeometryCells_pairwiseDisjoint {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ) :
    (Set.univ : Set (MacroVariant d)).PairwiseDisjoint
      (fun e => runGeometryCells (runGeometryPiece anchor r tail e)) := by
  intro e _ f _ hef
  apply Finset.disjoint_left.mpr
  intro u hu hv
  exact hef (runGeometryPiece_unique anchor r tail
    ((mem_runGeometryCells _ _).mp hu) ((mem_runGeometryCells _ _).mp hv))



















theorem TwoAxisCondition.rectangleCharge_eq_zero_of_two_multiple_sides
    {palette : Finset (Box 4)} (hP : TwoAxisCondition palette) (M : ℕ)
    (hM : ∀ R ∈ palette, ∀ i : Fin 4, (R i : ℕ) ∣ M)
    (side : Fin 4 → ℕ) (i j : Fin 4) (hij : i ≠ j)
    (hi : M ∣ side i) (hj : M ∣ side j) : rectangleCharge palette side = 0 := by
  classical
  let f (k : Fin 4) : RectangleChargeRing palette :=
    geometricFactor (chargeCoordinate palette k : RectangleChargeRing palette) (side k)
  have hpair : f i * f j = 0 := by
    obtain ⟨u, hu⟩ := geometricFactor_dvd_of_dvd
      (chargeCoordinate palette i : RectangleChargeRing palette) hi
    obtain ⟨v, hv⟩ := geometricFactor_dvd_of_dvd
      (chargeCoordinate palette j : RectangleChargeRing palette) hj
    dsimp [f]
    rw [hu, hv]
    calc
      _ = (geometricFactor (chargeCoordinate palette i : RectangleChargeRing palette) M *
          geometricFactor (chargeCoordinate palette j : RectangleChargeRing palette) M) * (u * v) := by ring
      _ = 0 := by rw [hP.twoAxisCharge_eq_zero_of_ne i j hij M hM, zero_mul]
  rw [rectangleCharge_eq_prod]
  change (∏ k : Fin 4, f k) = 0
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) f
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  rw [← mul_assoc, hpair, zero_mul]







theorem runGeometryPiece_core {d : ℕ} (anchor : Site d) (r tail : Fin d → ℕ) :
    runGeometryPiece anchor r tail (fun _ => false) = runGeometryBox anchor r := rfl

















end ContinuousRectangleTilings

end

/-!
# Aligned anchor classes with a uniform fringe profile

A rectangular index block of grid positions is grouped geometrically.
On each axis either there is a single position, or the retained fringe
fills one complete grid step. Under exactly this condition the disjoint
union of the copies is one contiguous rectangle. This supplies the
geometric input to the bounded core-and-rods compression.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators



namespace AlignedAnchorClass

variable {d : ℕ} (C : AlignedAnchorClass d)



















theorem cells_pairwiseDisjoint :
    (Set.univ : Set (Offset C.count)).PairwiseDisjoint
      (fun t => runGeometryCells (C.copyBox t)) := by
  intro t _ s _ hne
  apply Finset.disjoint_left.mpr
  intro u ht hs
  exact hne (C.copyBox_unique ((mem_runGeometryCells _ _).mp ht) ((mem_runGeometryCells _ _).mp hs))





end AlignedAnchorClass





















end ContinuousRectangleTilings

end

/-!
# Bounded rectangular-hull closure of marked grid edges

Grid cells are indexed by integer vectors. `MarkedPlaneExclusion` says
that two marked edges in the same direction, whose lower cell indices
are within distance two, cross the same coordinate plane. Under this
explicit hypothesis every finite cluster obtained from marked edges by
merging overlapping rectangular hulls has at most two cells per axis.

The geometric bridge still required by the archive is to attach an actual
coarse-face witness to each marked edge and derive this exclusion from
the witness-distance and separated-level estimates. This module does not
assume or assert any fragment-fatness conclusion.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings



namespace MacroIndexBlock























end MacroIndexBlock

































/-- The normal-coordinate part of the coarse-face bridge. Two grid planes
at most two meshes apart cannot have distinct well-separated witnesses;
one witness level cannot be close to two different grid planes either. -/
theorem grid_plane_indices_eq_of_separated_witnesses
    {mesh margin separation phase n m w z : ℤ}
    (hmargin : 0 ≤ margin) (hmesh : 2 * margin < mesh)
    (hseparation : 2 * mesh + 2 * margin < separation)
    (hindices : |n - m| ≤ 2)
    (hw : |w - (phase + n * mesh)| ≤ margin)
    (hz : |z - (phase + m * mesh)| ≤ margin)
    (hwz : w = z ∨ separation < |w - z|) : n = m := by
  have hmesh0 : 0 ≤ mesh := by omega
  have hnm := abs_le.mp hindices
  have hnmlow := mul_le_mul_of_nonneg_right hnm.1 hmesh0
  have hnmhigh := mul_le_mul_of_nonneg_right hnm.2 hmesh0
  have hw' := abs_le.mp hw
  have hz' := abs_le.mp hz
  have hwz_bound : |w - z| ≤ 2 * mesh + 2 * margin := by
    rw [abs_le]
    constructor <;> nlinarith
  have heq : w = z := by
    rcases hwz with heq | hfar
    · exact heq
    · omega
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep := mul_le_mul_of_nonneg_right (show n + 1 ≤ m by omega) hmesh0
    nlinarith
  · have hstep := mul_le_mul_of_nonneg_right (show m + 1 ≤ n by omega) hmesh0
    nlinarith



end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings





namespace RegulatedFaceFamily

variable {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)



















end RegulatedFaceFamily

/-- Continuous equivariant coarse boxes with comparable widths and an
arbitrary prescribed gap between distinct nearby levels. -/
theorem exists_regulatedCoarsePartition (d nearFactor gap : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ∃ boxes : FreeBinaryShift d → Site d → HalfOpenLatticeBox d,
      (∀ u, Continuous (fun x => boxes x u)) ∧
      (∀ x u, u ∈ (boxes x u).cells) ∧
      (∀ x u v, v ∈ (boxes x u).cells → boxes x v = boxes x u) ∧
      (∀ g x u, boxes (shiftFree g x) (g + u) = (boxes x u).translate g) ∧
      (∀ x u i, (gap : ℤ) < (boxes x u).upper i - (boxes x u).lower i ∧
        (boxes x u).upper i - (boxes x u).lower i ≤ 3 * (r : ℤ)) ∧
      (∀ x u v, CoordinateDistLE (nearFactor * r) v u → ∀ (i : Fin d) (a b : ℤ),
        (a = (boxes x u).lower i ∨ a = (boxes x u).upper i) →
        (b = (boxes x v).lower i ∨ b = (boxes x v).upper i) →
        a ≠ b → (gap : ℤ) < |a - b|) := by
  obtain ⟨F⟩ := exists_regulatedFaceFamily d nearFactor gap
  exact ⟨F.scale, F.scale_pos, F.boxAt, F.continuous_boxAt, F.boxAt_contains,
    fun x _ _ => F.boxAt_agrees_on_box x, F.boxAt_translate, F.boxAt_width,
    fun x _ _ h _ _ _ => F.boxAt_levels_separated x h⟩

end ContinuousRectangleTilings

/-!
# Physical coarse-face witnesses for macrogrid merging

A marked grid edge has a lattice site in its assigned coarse box adjacent
to the chosen parallel face. Its physical distance to the lower macrocell
anchor and the normal distance of the face level to the grid plane are
bounded separately. These explicit bounds let the regulated coarse-box
level theorem imply `MarkedPlaneExclusion`.

The remaining geometric choice is the physical reach: a tangential
marking rule must supply a witness satisfying the displayed full-distance
bound. No fragment-fatness assertion is made here.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings





theorem coarseFaceLevel_is_endpoint {d : ℕ} (boxes : Site d → HalfOpenLatticeBox d)
    (w : Site d) (i : Fin d) (upper : Bool) :
    coarseFaceLevel boxes w i upper = (boxes w).lower i ∨
      coarseFaceLevel boxes w i upper = (boxes w).upper i := by
  cases upper <;> simp [coarseFaceLevel]





/-- The physical bridge for any actual coarse-box assignment satisfying
the exact regulated level-separation predicate. -/
theorem markedPlaneExclusion_of_coarse_faces {d comparison gap M reach margin : ℕ}
    (boxes : Site d → HalfOpenLatticeBox d) (R : Box d) (phase : Offset R)
    (hmesh : ∀ i, (R i : ℕ) ≤ M)
    (hmargin : ∀ i, 2 * margin < (R i : ℕ))
    (hgap : 2 * M + 2 * margin < gap)
    (hcomparison : reach + 2 * M + reach ≤ comparison)
    (hlevels : ∀ w z : Site d, CoordinateDistLE comparison z w →
      ∀ (i : Fin d) (a b : ℤ),
        (a = (boxes w).lower i ∨ a = (boxes w).upper i) →
        (b = (boxes z).lower i ∨ b = (boxes z).upper i) →
        a ≠ b → (gap : ℤ) < |a - b|) :
    MarkedPlaneExclusion (MacroGridFaceMarked boxes R phase reach margin) := by
  intro u v i hmu hmv hclose
  obtain ⟨w, upper, _hadj, hw, hwlevel⟩ := hmu
  obtain ⟨z, upper', _hadj', hz, hzlevel⟩ := hmv
  have hanchors := periodicGridAnchor_distance R phase hmesh hclose
  have hzw : CoordinateDistLE comparison z w :=
    ((hz.triangle hanchors.symm).triangle hw.symm).mono hcomparison
  have hseparated : coarseFaceLevel boxes w i upper = coarseFaceLevel boxes z i upper' ∨
      (gap : ℤ) < |coarseFaceLevel boxes w i upper - coarseFaceLevel boxes z i upper'| := by
    by_cases heq : coarseFaceLevel boxes w i upper = coarseFaceLevel boxes z i upper'
    · exact Or.inl heq
    · exact Or.inr (hlevels w z hzw i _ _
        (coarseFaceLevel_is_endpoint boxes w i upper)
        (coarseFaceLevel_is_endpoint boxes z i upper') heq)
  have hmargin' : 2 * (margin : ℤ) < (R i : ℤ) := by exact_mod_cast hmargin i
  have hgap' : 2 * (R i : ℤ) + 2 * (margin : ℤ) < (gap : ℤ) := by
    have h := lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hmesh i))
      (2 * margin)) hgap
    exact_mod_cast h
  have heq := grid_plane_indices_eq_of_separated_witnesses (Nat.cast_nonneg margin)
    hmargin' hgap'
    (show |(u i + 1) - (v i + 1)| ≤ 2 by simpa using hclose i)
    hwlevel hzlevel hseparated
  omega

theorem RegulatedFaceFamily.macroGridFaceMarked_exclusion
    {d nearFactor gap M reach margin : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (R : Box d) (phase : Offset R)
    (hmesh : ∀ i, (R i : ℕ) ≤ M)
    (hmargin : ∀ i, 2 * margin < (R i : ℕ))
    (hgap : 2 * M + 2 * margin < gap)
    (hcomparison : reach + 2 * M + reach ≤ nearFactor * F.scale) :
    MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin) := by
  apply markedPlaneExclusion_of_coarse_faces (F.boxAt x) R phase hmesh hmargin hgap hcomparison
  intro w z hnear i a b ha hb hab
  exact F.boxAt_levels_separated x hnear ha hb hab





end ContinuousRectangleTilings

/-!
# Actual coarse-face mark profiles

Actual marks depend on reach-expanded tangential face windows. This file
characterizes those witness windows and uses their finite index endpoints
for local mark profiles. A repeated local profile on adjacent anchors
forces the merged carrier to occupy one cell along that variable axis.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings



























































theorem actualMarkIndexWindows_card_le {d : ℕ} (chart : Finset (HalfOpenLatticeBox d))
    (R : Box d) (phase : Offset R) (reach margin : ℕ) :
    (actualMarkIndexWindows chart R phase reach margin).card ≤ chart.card * (d * 2) := by
  classical
  apply Finset.card_biUnion_le_card_mul
  intro C _
  exact Finset.card_image_le.trans (by simp)

theorem shiftedWindowCuts_card_le {d : ℕ} (windows : Finset (HalfOpenLatticeBox d)) (j : Fin d) :
    (shiftedWindowCuts windows j).card ≤ windows.card * 6 := by
  apply Finset.card_biUnion_le_card_mul
  intro W _
  let a := W.lower j - 1
  let b := W.lower j
  let c := W.lower j + 1
  let e := W.upper j - 1
  let f := W.upper j
  let g := W.upper j + 1
  change ({a, b, c, e, f, g} : Finset ℤ).card ≤ 6
  have h₁ := Finset.card_insert_le a ({b, c, e, f, g} : Finset ℤ)
  have h₂ := Finset.card_insert_le b ({c, e, f, g} : Finset ℤ)
  have h₃ := Finset.card_insert_le c ({e, f, g} : Finset ℤ)
  have h₄ := Finset.card_insert_le e ({f, g} : Finset ℤ)
  have h₅ := Finset.card_insert_le f ({g} : Finset ℤ)
  simp only [Finset.card_singleton] at h₅
  omega

/-- Actual mark profiles have a bounded number of labels in terms of the
number of real coarse boxes in the witness chart, independent of their
side lengths and of the number of grid positions being grouped. -/
theorem actualMarkProfile_card_le {d : ℕ} (chart : Finset (HalfOpenLatticeBox d))
    (R : Box d) (phase : Offset R) (reach margin : ℕ) :
    Fintype.card ((j : Fin d) → Fin
      ((shiftedWindowCuts (actualMarkIndexWindows chart R phase reach margin) j).card + 1)) ≤
      (12 * d * chart.card + 1) ^ d := by
  have hwin := actualMarkIndexWindows_card_le chart R phase reach margin
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∏ _j : Fin d, (12 * d * chart.card + 1) := by
      apply Finset.prod_le_prod
      · intro j _
        exact Nat.zero_le _
      · intro j _
        have hcuts := shiftedWindowCuts_card_le (actualMarkIndexWindows chart R phase reach margin) j
        nlinarith
    _ = _ := by simp

end ContinuousRectangleTilings

end

/-!
# Fat intersections of completed macrogrid carriers

The marking rule reads adjacent coarse-box sites within physical reach.
A completed cluster cannot have a marked edge leading to an outside cell.
For a cluster with at most two cells per axis, reach `3*M` suffices to
detect each coarse face strictly inside its physical carrier and near an
outer parallel endpoint. Here `M` bounds every macrogrid side.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings







private theorem macro_edge_contains_lower {d : ℕ} (u : Site d) (i : Fin d) :
    (MacroIndexBlock.edge u i).Contains u := by
  intro j
  change u j ≤ u j ∧ u j ≤ Function.update u i (u i + 1) j
  by_cases hji : j = i
  · subst j; simp
  · simp [Function.update_of_ne hji]

private theorem macro_edge_contains_upper {d : ℕ} (u : Site d) (i : Fin d) :
    (MacroIndexBlock.edge u i).Contains (Function.update u i (u i + 1)) := by
  intro j
  change u j ≤ Function.update u i (u i + 1) j ∧
    Function.update u i (u i + 1) j ≤ Function.update u i (u i + 1) j
  by_cases hji : j = i
  · subst j; simp
  · simp [Function.update_of_ne hji]

private theorem macro_block_valid {d : ℕ} {mark : Site d → Fin d → Prop}
    {center : Site d} {B : MacroIndexBlock d}
    (hclass : ∀ u, B.Contains u ↔ MacroMergeEquivalent mark center u) :
    ∀ i, B.lower i ≤ B.upper i := by
  have hc := (hclass center).mpr (MacroMergeEquivalent.refl mark center)
  intro i
  exact (hc i).1.trans (hc i).2

theorem macro_final_block_lower_boundary_unmarked {d : ℕ}
    {mark : Site d → Fin d → Prop} {center : Site d} {B : MacroIndexBlock d}
    (hclass : ∀ u, B.Contains u ↔ MacroMergeEquivalent mark center u) (i : Fin d) :
    ¬ mark (macroLowerBoundaryOrigin B i) i := by
  intro hm
  let u := macroLowerBoundaryOrigin B i
  have hnext : Function.update u i (u i + 1) = B.lower := by
    funext j
    by_cases hji : j = i
    · subst j; simp [u, macroLowerBoundaryOrigin]
    · simp [u, macroLowerBoundaryOrigin, Function.update_of_ne hji]
  have hedge : MacroMergeEquivalent mark u B.lower := by
    rw [← hnext]
    exact ⟨.edge u i, .edge u i hm, macro_edge_contains_lower u i, macro_edge_contains_upper u i⟩
  have hlo : B.Contains B.lower := fun j => ⟨le_rfl, macro_block_valid hclass j⟩
  have hu := (hclass u).mpr (((hclass B.lower).mp hlo).trans hedge.symm)
  have hi := (hu i).1
  change B.lower i ≤ Function.update B.lower i (B.lower i - 1) i at hi
  simp only [Function.update_self] at hi
  omega

theorem macro_final_block_upper_boundary_unmarked {d : ℕ}
    {mark : Site d → Fin d → Prop} {center : Site d} {B : MacroIndexBlock d}
    (hclass : ∀ u, B.Contains u ↔ MacroMergeEquivalent mark center u) (i : Fin d) :
    ¬ mark (macroUpperBoundaryOrigin B i) i := by
  intro hm
  let u := macroUpperBoundaryOrigin B i
  have hu : B.Contains u := by
    intro j
    by_cases hji : j = i
    · subst j; simp [u, macroUpperBoundaryOrigin, macro_block_valid hclass]
    · simp [u, macroUpperBoundaryOrigin, Function.update_of_ne hji, macro_block_valid hclass]
  have hedge : MacroMergeEquivalent mark u (Function.update u i (u i + 1)) :=
    ⟨.edge u i, .edge u i hm, macro_edge_contains_lower u i, macro_edge_contains_upper u i⟩
  have hnext := (hclass _).mpr (((hclass u).mp hu).trans hedge)
  have hi := (hnext i).2
  simp only [Function.update_self] at hi
  change Function.update B.lower i (B.upper i) i + 1 ≤ B.upper i at hi
  simp only [Function.update_self] at hi
  omega











theorem macro_lower_boundary_plane {d : ℕ} (R : Box d) (phase : Offset R)
    (B : MacroIndexBlock d) (i : Fin d) :
    offsetVector phase i + (macroLowerBoundaryOrigin B i i + 1) * (R i : ℤ) =
      (macroCarrierBox R phase B).lower i := by
  simp [macroLowerBoundaryOrigin, macroCarrierBox, periodicGridAnchor]

theorem macro_upper_boundary_plane {d : ℕ} (R : Box d) (phase : Offset R)
    (B : MacroIndexBlock d) (i : Fin d) :
    offsetVector phase i + (macroUpperBoundaryOrigin B i i + 1) * (R i : ℤ) =
      (macroCarrierBox R phase B).upper i := by
  simp [macroUpperBoundaryOrigin, macroCarrierBox]









end ContinuousRectangleTilings

/-!
# Uniform actual carrier intersections on refined anchor classes

The geometric refinement cuts at the indices of the two coarse interval
endpoints and their successors. A nonsingleton index class cannot contain
a partial one-step fringe. Intersections therefore retain fixed fringes
on stationary axes and full grid steps on genuinely variable axes.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators











namespace AlignedAnchorClass

variable {d : ℕ} (C : AlignedAnchorClass d)









































theorem incidenceCuts_card_le (D : HalfOpenLatticeBox d) (i : Fin d) :
    (C.incidenceCuts D i).card ≤ 4 := by
  let a := (D.lower i - C.origin i) / (C.step i : ℤ)
  let b := (D.upper i - C.origin i) / (C.step i : ℤ)
  change ({a, a + 1, b, b + 1} : Finset ℤ).card ≤ 4
  have h₁ := Finset.card_insert_le a ({a + 1, b, b + 1} : Finset ℤ)
  have h₂ := Finset.card_insert_le (a + 1) ({b, b + 1} : Finset ℤ)
  have h₃ := Finset.card_insert_le b ({b + 1} : Finset ℤ)
  simp only [Finset.card_singleton] at h₃
  omega

theorem chartIncidenceCuts_card_le (chart : Finset (HalfOpenLatticeBox d)) (i : Fin d) :
    (C.chartIncidenceCuts chart i).card ≤ chart.card * 4 := by
  apply Finset.card_biUnion_le_card_mul
  intro D _
  exact C.incidenceCuts_card_le D i

/-- The additional geometric refinement costs a uniformly bounded number
of labels for one fixed actual coarse chart. -/
theorem chartIncidenceProfile_card_le (chart : Finset (HalfOpenLatticeBox d)) :
    Fintype.card ((i : Fin d) → Fin ((C.chartIncidenceCuts chart i).card + 1)) ≤
      (4 * chart.card + 1) ^ d := by
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  calc
    _ ≤ ∏ _i : Fin d, (4 * chart.card + 1) := by
      apply Finset.prod_le_prod
      · intro i _
        exact Nat.zero_le _
      · intro i _
        have hcard := C.chartIncidenceCuts_card_le chart i
        omega
    _ = _ := by simp



end AlignedAnchorClass

end ContinuousRectangleTilings

end

/-!
# Signed currents after replacing phase grids by fat hull classes

The quotient classes of the completed grid merging give an exact partition
of physical lattice sites. Under the regulated hypotheses their fibers
are precisely the fat rectangular carriers already constructed. Finite
regions split into finitely many such fibers, so signed all-phase weights
preserve every additive cell charge, without a positivity assumption.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

















theorem grid_index_in_block_iff_mem_carrier {d : ℕ} (R : Box d) (phase : Offset R)
    (B : MacroIndexBlock d) (u : Site d) :
    B.Contains (periodicGridEquiv R phase u).1 ↔ u ∈ (macroCarrierBox R phase B).cells := by
  have hu := (periodicGridEquiv R phase).symm_apply_apply u
  rw [periodicGridEquiv_symm_apply] at hu
  constructor
  · intro hk i
    have hki := hk i
    have hpos : 0 < (R i : ℤ) := by exact_mod_cast (R i).property
    have ho0 : 0 ≤ (((periodicGridEquiv R phase u).2 i).val : ℤ) := Nat.cast_nonneg _
    have ho : (((periodicGridEquiv R phase u).2 i).val : ℤ) < (R i : ℤ) := by
      exact_mod_cast ((periodicGridEquiv R phase u).2 i).isLt
    have hui := congrFun hu i
    change (offsetVector phase i + (periodicGridEquiv R phase u).1 i * (R i : ℤ)) +
      (((periodicGridEquiv R phase u).2 i).val : ℤ) = u i at hui
    have hlo := mul_le_mul_of_nonneg_right hki.1 hpos.le
    have hhi := mul_le_mul_of_nonneg_right hki.2 hpos.le
    change offsetVector phase i + B.lower i * (R i : ℤ) ≤ u i ∧
      u i < offsetVector phase i + (B.upper i + 1) * (R i : ℤ)
    constructor <;> nlinarith
  · intro hp i
    have hpi := hp i
    have hpos : 0 < (R i : ℤ) := by exact_mod_cast (R i).property
    have ho0 : 0 ≤ (((periodicGridEquiv R phase u).2 i).val : ℤ) := Nat.cast_nonneg _
    have ho : (((periodicGridEquiv R phase u).2 i).val : ℤ) < (R i : ℤ) := by
      exact_mod_cast ((periodicGridEquiv R phase u).2 i).isLt
    have hui := congrFun hu i
    change (offsetVector phase i + (periodicGridEquiv R phase u).1 i * (R i : ℤ)) +
      (((periodicGridEquiv R phase u).2 i).val : ℤ) = u i at hui
    change offsetVector phase i + B.lower i * (R i : ℤ) ≤ u i ∧
      u i < offsetVector phase i + (B.upper i + 1) * (R i : ℤ) at hpi
    constructor
    · by_contra hbad
      have hstep := mul_le_mul_of_nonneg_right
        (show (periodicGridEquiv R phase u).1 i + 1 ≤ B.lower i by omega) hpos.le
      nlinarith
    · by_contra hbad
      have hstep := mul_le_mul_of_nonneg_right
        (show B.upper i + 1 ≤ (periodicGridEquiv R phase u).1 i by omega) hpos.le
      nlinarith













theorem sum_all_phase_macro_weights {d : ℕ} (palette : Finset (Box d))
    (a b : ℕ+) (c : Box d → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant d,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1) :
    (∑ R ∈ palette, ∑ e : MacroVariant d, ∑ _phase : Offset (expandedBox a b R e),
      c R * macroVariantWeight e) = 1 := by
  have hphase : ∀ R : Box d, ∀ e : MacroVariant d,
      (∑ _phase : Offset (expandedBox a b R e), c R * macroVariantWeight e) =
        (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ) := by
    intro R e
    simp only [Finset.sum_const, Finset.card_univ, periodicGrid_phase_count, nsmul_eq_mul]
    ring
  simpa only [hphase] using hweights









end ContinuousRectangleTilings

end

/-!
# Joint fibers of actual representative anchors

The domain is a literal finite half-open box of grid indices. Joint mark
and incidence labels have rectangular fibers. Only lower-corner indices
of completed classes are retained, so each actual carrier is counted once.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators



















theorem MergedLowerCorner.unique {d : ℕ} {mark : Site d → Fin d → Prop} {u v : Site d}
    (hu : MergedLowerCorner mark u) (hv : MergedLowerCorner mark v)
    (huv : MacroMergeEquivalent mark u v) : u = v := by
  funext i
  exact le_antisymm (hu v huv i) (hv u huv.symm i)























/-- Literal charge is preserved while selecting one lower-corner index
per completed carrier and grouping the complete joint fibers. -/
theorem ownerRepresentative_sum_fibers {d nearFactor gap : ℕ} {A : Type*} [AddCommMonoid A]
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (I : HalfOpenLatticeBox d)
    (incidenceCuts : Fin d → Finset ℤ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (charge : Site d → A) :
    (∑ u ∈ ownerRepresentatives F x R phase reach margin I, charge u) =
      ∑ q ∈ ownerRepresentativeLabels F x R phase reach margin I incidenceCuts,
        ∑ u ∈ jointAnchorFiber I (ownerMarkCuts F x R phase reach margin I) incidenceCuts q, charge u := by
  classical
  have h := Finset.sum_fiberwise_of_maps_to
    (s := ownerRepresentatives F x R phase reach margin I)
    (t := ownerRepresentativeLabels F x R phase reach margin I incidenceCuts)
    (fun u hu => Finset.mem_image_of_mem
      (jointAnchorLabel (ownerMarkCuts F x R phase reach margin I) incidenceCuts) hu) charge
  change (∑ u ∈ ownerRepresentatives F x R phase reach margin I, charge u) = _
  calc
    _ = ∑ q ∈ ownerRepresentativeLabels F x R phase reach margin I incidenceCuts,
        ∑ u ∈ (ownerRepresentatives F x R phase reach margin I).filter
          (fun u => jointAnchorLabel (ownerMarkCuts F x R phase reach margin I) incidenceCuts u = q),
            charge u := h.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q hq
      have heq : (ownerRepresentatives F x R phase reach margin I).filter
          (fun u => jointAnchorLabel (ownerMarkCuts F x R phase reach margin I) incidenceCuts u = q) =
          jointAnchorFiber I (ownerMarkCuts F x R phase reach margin I) incidenceCuts q := by
        ext u
        constructor
        · intro hu
          obtain ⟨hu, huq⟩ := Finset.mem_filter.mp hu
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, huq⟩
        · intro hu
          exact Finset.mem_filter.mpr ⟨ownerRepresentative_fiber_subset F x R phase reach margin I
            incidenceCuts hexcl hq hu, (Finset.mem_filter.mp hu).2⟩
      rw [heq]

theorem ownerRepresentativeLabels_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (I : HalfOpenLatticeBox d)
    (chart : Finset (HalfOpenLatticeBox d)) :
    (ownerRepresentativeLabels F x R phase reach margin I (ownerIncidenceCuts chart R phase)).card ≤
      (12 * d * (actualWitnessChart (F.boxAt x) R phase reach (ownerProfileOrigins I)).card + 1) ^ d *
        (4 * chart.card + 1) ^ d := by
  have hlabels := Finset.card_le_univ
    (ownerRepresentativeLabels F x R phase reach margin I (ownerIncidenceCuts chart R phase))
  have hmark := actualMarkProfile_card_le
    (actualWitnessChart (F.boxAt x) R phase reach (ownerProfileOrigins I)) R phase reach margin
  let baseClass : AlignedAnchorClass d :=
    ⟨offsetVector phase, R, R, (fun _ => 1), fun _ => Or.inl rfl⟩
  have hinc := baseClass.chartIncidenceProfile_card_le chart
  have hcard : (ownerRepresentativeLabels F x R phase reach margin I (ownerIncidenceCuts chart R phase)).card ≤
      Fintype.card (EndpointProfile (ownerMarkCuts F x R phase reach margin I)) *
        Fintype.card (EndpointProfile (ownerIncidenceCuts chart R phase)) := by
    simpa only [Fintype.card_prod] using hlabels
  exact hcard.trans (Nat.mul_le_mul hmark hinc)

































theorem ActualAlignedFiber.sum_indices {d : ℕ} {mark : Site d → Fin d → Prop}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber mark R phase S chart) {A : Type*} [AddCommMonoid A] (charge : Site d → A) :
    (∑ u ∈ S, charge u) = ∑ t : Offset T.family.count, charge (T.lower + offsetVector t) := by
  calc
    _ = ∑ u ∈ runOffsetCells T.lower (fun i => (T.family.count i : ℕ)), charge u :=
      congrArg (fun U : Finset (Site d) => ∑ u ∈ U, charge u) T.index_cells
    _ = _ := by unfold runOffsetCells; rw [Finset.sum_map]; rfl



theorem ActualAlignedFiber.piece_eq_intersection {d : ℕ} {mark : Site d → Fin d → Prop}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber mark R phase S chart) (region : Finset (Site d)) (t : Offset T.family.count) :
    representativeCarrierPiece mark R phase region (T.lower + offsetVector t) =
      region ∩ runGeometryCells (T.family.copyBox t) := by
  classical
  ext z
  simp only [representativeCarrierPiece, Finset.mem_filter, Finset.mem_inter, mem_runGeometryCells]
  rw [T.copy_box t, ← grid_index_in_block_iff_mem_carrier]
  exact and_congr Iff.rfl (T.copy_class t (periodicGridEquiv R phase z).1).symm

theorem ActualAlignedFiber.current_sum {d : ℕ} {mark : Site d → Fin d → Prop}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber mark R phase S chart) (palette : Finset (Box d)) (region : Finset (Site d)) :
    (∑ u ∈ S, finiteRegionCharge palette (representativeCarrierPiece mark R phase region u)) =
      ∑ t : Offset T.family.count, finiteRegionCharge palette (region ∩ runGeometryCells (T.family.copyBox t)) := by
  rw [T.sum_indices]
  simp only [T.piece_eq_intersection]



/-- End-to-end representative-side current grouping. Each completed carrier
is counted at its lower corner, then each actual joint fiber is replaced
by its exact aligned carrier family without changing any literal charge. -/
theorem owner_joint_current_aggregate {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (I : HalfOpenLatticeBox d)
    (chart : Finset (HalfOpenLatticeBox d))
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (palette : Finset (Box d)) (region : Finset (Site d)) :
    (∑ u ∈ ownerRepresentatives F x R phase reach margin I,
      finiteRegionCharge palette (representativeCarrierPiece
        (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase region u)) =
      ∑ q : ↥(ownerRepresentativeLabels F x R phase reach margin I (ownerIncidenceCuts chart R phase)),
        ∑ t : Offset (ownerJointCatalogue F x R phase reach margin I chart hexcl q).family.count,
          finiteRegionCharge palette (region ∩ runGeometryCells
            ((ownerJointCatalogue F x R phase reach margin I chart hexcl q).family.copyBox t)) := by
  classical
  rw [ownerRepresentative_sum_fibers F x R phase reach margin I (ownerIncidenceCuts chart R phase) hexcl]
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro q _
  exact (ownerJointCatalogue F x R phase reach margin I chart hexcl q).current_sum palette region







/-- The real owner-domain catalogue count is independent of its number of
grid positions, of the coarse scale, and of the lengths of its sides. -/
theorem actual_owner_joint_catalogue_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin B : ℕ) (owner : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ B * F.scale) :
    let I := actualOwnerIndexDomain F x R phase owner
    let chart := actualWitnessChart (F.boxAt x) R phase reach (ownerProfileOrigins I)
    (ownerRepresentativeLabels F x R phase reach margin I (ownerIncidenceCuts chart R phase)).card ≤
      (12 * d * actualCoarseChartBound d (4 + B) + 1) ^ d *
        (4 * actualCoarseChartBound d (4 + B) + 1) ^ d := by
  let I := actualOwnerIndexDomain F x R phase owner
  let chart := actualWitnessChart (F.boxAt x) R phase reach (ownerProfileOrigins I)
  have hchart := F.actualWitnessChart_card_le x R phase reach 4 B (ownerProfileOrigins I) owner
    (actual_owner_profile_origins_near F x R phase owner hmesh) hreach
  have hlabels := ownerRepresentativeLabels_card_le F x R phase reach margin I chart
  have hmark := Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left (12 * d) hchart) 1) d
  have hinc := Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hchart) 1) d
  exact hlabels.trans (Nat.mul_le_mul hmark hinc)







end ContinuousRectangleTilings

end

/-!
# Finite interface loads from actual owner catalogues

Incoming owners are counted from the physical support of actual merged
carriers. Catalogue/slot/core-or-axis labels then give an explicit finite
bound for charge descriptions, including owners adjacent to the target.
This does not assert a positive routing or placement of those descriptions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators



























theorem localInterfaceLabel_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin B : ℕ) (owner : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ B * F.scale) :
    Fintype.card (LocalInterfaceLabel F x R phase reach margin owner) ≤ localInterfaceLoadBound d B := by
  have hlabels := actual_owner_joint_catalogue_card_le F x R phase reach margin B owner hmesh hreach
  have hchart := F.actualWitnessChart_card_le x R phase reach 4 B
    (ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner)) owner
    (actual_owner_profile_origins_near F x R phase owner hmesh) hreach
  simp only [LocalInterfaceLabel, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  change _ ≤ interfaceCatalogueBound d B * actualCoarseChartBound d (4 + B) * (d + 1)
  simpa only [interfaceCatalogueBound, Nat.mul_assoc] using
    Nat.mul_le_mul hlabels (Nat.mul_le_mul_right (d + 1) hchart)

theorem incomingInterfaceLabel_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin B : ℕ) (target : Site d)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ B * F.scale) :
    Fintype.card (IncomingInterfaceLabel F x R phase reach margin target) ≤ incomingInterfaceLoadBound d B := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _owner : ↥(nearbyAssignedBoxes F x 5 target), localInterfaceLoadBound d B := by
      apply Finset.sum_le_sum
      intro owner _
      exact localInterfaceLabel_card_le F x R phase reach margin B owner.val.lower hmesh hreach
    _ = (nearbyAssignedBoxes F x 5 target).card * localInterfaceLoadBound d B := by
      simp [Finset.sum_const]
    _ ≤ _ := Nat.mul_le_mul_right (localInterfaceLoadBound d B) (nearbyAssignedBoxes_card_le F x 5 target)































end ContinuousRectangleTilings

end

/-!
# Coherent incidence vectors of actual complete carriers

The vector is obtained by partitioning one physical region by the actual
coarse-owner map. Grouping an aligned family preserves this entire vector
at once. When the original tile sides divide the macro mesh, every complete
family has an explicit original-grid tiling, and its incidence vector is
balanced. This concerns full carriers, before any independent slot choices.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators











theorem actualCarrierVector_eq_zero_outside {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (P : Finset (Box d)) (U : Finset (Site d)) {D : HalfOpenLatticeBox d}
    (hD : D ∉ actualCarrierSlots F x U) : actualCarrierVector F x P U D = 0 := by
  classical
  have he : actualCarrierFragment F x U D = ∅ := by
    ext z
    simp only [actualCarrierFragment, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hz he
    exact hD (Finset.mem_image.mpr ⟨z, hz, he⟩)
  simp only [actualCarrierVector, he, finiteRegionCharge, Finset.sum_empty]

theorem AlignedAnchorClass.actualCarrierVector_eq_sum {d nearFactor gap : ℕ}
    (C : AlignedAnchorClass d) (F : RegulatedFaceFamily d nearFactor gap)
    (x : FreeBinaryShift d) (P : Finset (Box d)) :
    actualCarrierVector F x P (runGeometryCells C.assembledBox) =
      fun D => ∑ t : Offset C.count,
        actualCarrierVector F x P (runGeometryCells (C.copyBox t)) D := by
  classical
  funext D
  let weight (z : Site d) : RectangleChargeRing P :=
    if F.boxAt x z = D then Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial z) else 0
  have h : (∑ z ∈ runGeometryCells C.assembledBox, weight z) =
      ∑ t : Offset C.count, ∑ z ∈ runGeometryCells (C.copyBox t), weight z := by
    rw [← C.cells_partition]
    exact Finset.sum_biUnion (by simpa only [Finset.coe_univ] using C.cells_pairwiseDisjoint)
  simpa only [actualCarrierVector, actualCarrierFragment, finiteRegionCharge, Finset.sum_filter,
    weight] using h





















































end ContinuousRectangleTilings

end

/-!
# Literal transverse slice routing and common normal intervals

A genuinely variable axis of a refined aligned class is wholly contained
in every coarse slot it meets. Consequently owner labels are constant on
normal lines. This permits one projected face routing to be used through
the complete original normal interval, rather than independently choosing
a routing at each height.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators































/-- Every owner fragment is the extrusion of one fixed projected fragment
through the literal full interval, including its original endpoints. -/
theorem NormalOwnerInvariant.fragment_extruded {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} (h : NormalOwnerInvariant F x B i)
    (L : ℕ) (hLpos : 0 < L) (hside : B.upper i = B.lower i + (L : ℤ))
    (D : HalfOpenLatticeBox 4) :
    actualCarrierFragment F x (runGeometryCells B) D =
      extrudedRegion i (B.lower i) L
        (projectedRegionSlice i (B.lower i) (actualCarrierFragment F x (runGeometryCells B) D)) := by
  classical
  have hbase : B.lower i ≤ B.lower i ∧ B.lower i < B.upper i :=
    ⟨le_rfl, by rw [hside]; exact lt_add_of_pos_right _ (by exact_mod_cast hLpos)⟩
  ext u
  have he : Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (u i) (Fin.removeNth i u) = u :=
    Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
  constructor
  · intro hu
    have huB := (mem_runGeometryCells _ _).mp (Finset.mem_filter.mp hu).1
    have hz := huB i
    have hp : Fin.removeNth i u ∈ projectedRegionSlice i (u i)
        (actualCarrierFragment F x (runGeometryCells B) D) := by
      rw [mem_projectedRegionSlice, he]
      exact hu
    rw [h.slice_fragment_eq hz hbase D] at hp
    apply (mem_extrudedRegion _ _ _ _ _).mpr
    exact ⟨hz.1, by rw [← hside]; exact hz.2, hp⟩
  · intro hu
    obtain ⟨hlo, hhi, hp⟩ := (mem_extrudedRegion _ _ _ _ _).mp hu
    have hz : B.lower i ≤ u i ∧ u i < B.upper i := ⟨hlo, by rw [hside]; exact hhi⟩
    rw [h.slice_fragment_eq hbase hz D, mem_projectedRegionSlice, he] at hp
    exact hp

theorem NormalOwnerInvariant.fragment_charge_lift {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {B : HalfOpenLatticeBox 4} {i : Fin 4} (h : NormalOwnerInvariant F x B i)
    (P : Finset (Box 4)) (L : ℕ) (hLpos : 0 < L)
    (hside : B.upper i = B.lower i + (L : ℤ))
    (hL : ∀ A ∈ P, (A i : ℕ) ∣ L) (D : HalfOpenLatticeBox 4) :
    projectedExtrusionChargeMap P i (B.lower i) L hL
      (finiteRegionCharge (deleteAxisPalette P i)
        (projectedRegionSlice i (B.lower i) (actualCarrierFragment F x (runGeometryCells B) D))) =
      actualCarrierVector F x P (runGeometryCells B) D := by
  unfold actualCarrierVector
  conv_rhs => rw [h.fragment_extruded L hLpos hside D]
  exact projectedExtrusionChargeMap_finiteRegion P i (B.lower i) L hL _

/-- Lifting all weights through one unchanged interval recovers exactly
the entire four-dimensional owner-incidence vector. -/
theorem common_interval_routing_lift_balance {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (P : Finset (Box 4)) (B : HalfOpenLatticeBox 4) (i : Fin 4)
    (hstable : NormalOwnerInvariant F x B i) (L : ℕ) (hLpos : 0 < L)
    (hside : B.upper i = B.lower i + (L : ℤ)) (hL : ∀ A ∈ P, (A i : ℕ) ∣ L)
    {V : Type*} [Fintype V] (owner : V → HalfOpenLatticeBox 4)
    (f : V → V → RectangleChargeRing (deleteAxisPalette P i))
    (hbalance : ∀ D, (∑ E, f E D) - (∑ E, f D E) =
      finiteRegionCharge (deleteAxisPalette P i)
        (projectedRegionSlice i (B.lower i) (actualCarrierFragment F x (runGeometryCells B) (owner D)))) :
    ∀ D, (∑ E, projectedExtrusionChargeMap P i (B.lower i) L hL (f E D)) -
        (∑ E, projectedExtrusionChargeMap P i (B.lower i) L hL (f D E)) =
      actualCarrierVector F x P (runGeometryCells B) (owner D) := by
  intro D
  have h := congrArg (projectedExtrusionChargeMap P i (B.lower i) L hL) (hbalance D)
  rw [map_sub, map_sum, map_sum, hstable.fragment_charge_lift P L hLpos hside hL] at h
  exact h



end ContinuousRectangleTilings

end

/-!
# Coherent compression of the complete actual owner-incidence vector

Each multi-tail piece has two genuinely variable axes. Normal owner
constancy retains both complete M-divisible intervals in each nonempty
actual owner fragment, so that fragment itself has zero charge. Thus the
literal geometric partition compresses the entire vector simultaneously.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators







/-- A nonempty actual owner fragment keeps the full normal side whenever
the owner label is constant along that side. -/
theorem NormalOwnerInvariant.intersection_full_axis {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {B : HalfOpenLatticeBox d} {i : Fin d} (h : NormalOwnerInvariant F x B i)
    (D : HalfOpenLatticeBox d)
    (hnonempty : (actualCarrierFragment F x (runGeometryCells B) D).Nonempty) :
    (literalBoxIntersection B D).lower i = B.lower i ∧
      (literalBoxIntersection B D).upper i = B.upper i := by
  classical
  obtain ⟨z, hz⟩ := hnonempty
  obtain ⟨hzB, hzD⟩ := Finset.mem_filter.mp hz
  have hzB' := (mem_runGeometryCells _ _).mp hzB
  have hpositive : B.lower i < B.upper i := (hzB' i).1.trans_lt (hzB' i).2
  have hlabel (a : ℤ) (ha : B.lower i ≤ a ∧ a < B.upper i) :
      F.boxAt x (Function.update z i a) = D := by
    have he := h z hzB' _ (mem_box_normal_update B hzB' i a ha)
      (fun k hki => (Function.update_of_ne hki _ _).symm)
    exact he.symm.trans hzD
  have hlo := F.boxAt_contains x (Function.update z i (B.lower i)) i
  rw [hlabel _ ⟨le_rfl, hpositive⟩] at hlo
  simp only [Function.update_self] at hlo
  have hhi := F.boxAt_contains x (Function.update z i (B.upper i - 1)) i
  rw [hlabel _ ⟨by omega, by omega⟩] at hhi
  simp only [Function.update_self] at hhi
  exact ⟨max_eq_left hlo.1, min_eq_left (by omega)⟩

namespace VariableRunTemplate

variable {d M base h0 : ℕ} {C : AlignedAnchorClass d} (T : VariableRunTemplate C M base h0)



theorem piece_subset (e : MacroVariant d) : (T.piece e).cells ⊆ C.assembledBox.cells := by
  rw [T.assembled_box]
  exact runGeometryPiece_subset C.origin T.core (fun i => M * T.tails i) e

theorem piece_tail_width (e : MacroVariant d) (i : Fin d) (hi : e i = true) :
    (T.piece e).upper i - (T.piece e).lower i = ((M * T.tails i : ℕ) : ℤ) := by
  simp only [piece, runGeometryPiece, runGeometryBox, runPieceSides, hi, if_true, add_sub_cancel_left]

theorem tail_ne_zero_of_piece_nonempty (e : MacroVariant d) (i : Fin d) (hi : e i = true)
    (hnonempty : (T.piece e).cells.Nonempty) : T.tails i ≠ 0 := by
  obtain ⟨z, hz⟩ := hnonempty
  have hwidth : (0 : ℤ) < (T.piece e).upper i - (T.piece e).lower i := by
    have hi := hz i
    omega
  rw [T.piece_tail_width e i hi] at hwidth
  intro he
  simp only [he, Nat.mul_zero, Nat.cast_zero, lt_self_iff_false] at hwidth

theorem actualCarrierVector_partition {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (P : Finset (Box d)) :
    actualCarrierVector F x P (runGeometryCells C.assembledBox) =
      fun D => ∑ e : MacroVariant d, actualCarrierVector F x P (runGeometryCells (T.piece e)) D := by
  classical
  funext D
  let weight (z : Site d) : RectangleChargeRing P :=
    if F.boxAt x z = D then Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial z) else 0
  have h : (∑ z ∈ runGeometryCells C.assembledBox, weight z) =
      ∑ e : MacroVariant d, ∑ z ∈ runGeometryCells (T.piece e), weight z := by
    rw [T.assembled_box, ← runGeometryCells_partition]
    exact Finset.sum_biUnion (by simpa only [Finset.coe_univ, piece] using
      runGeometryCells_pairwiseDisjoint C.origin T.core (fun i => M * T.tails i))
  simpa only [actualCarrierVector, actualCarrierFragment, finiteRegionCharge, Finset.sum_filter,
    weight] using h

end VariableRunTemplate

/-- Cancellation is proved separately at every actual owner identifier.
No independent replacement charge is selected for the different slots. -/
theorem actual_multi_tail_owner_charge_zero {nearFactor gap meshBound M base h0 : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ k, (R k : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (T : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (hM : ∀ A ∈ P, ∀ k : Fin 4, (A k : ℕ) ∣ M)
    (e : MacroVariant 4) (i j : Fin 4) (hij : i ≠ j) (hi : e i = true) (hj : e j = true)
    (D : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P (runGeometryCells (T.piece e)) D = 0 := by
  classical
  let B := T.piece e
  by_cases hn : (actualCarrierFragment F x (runGeometryCells B) D).Nonempty
  · obtain ⟨z, hz⟩ := hn
    have hn' : (actualCarrierFragment F x (runGeometryCells B) D).Nonempty := ⟨z, hz⟩
    have hzB := (mem_runGeometryCells _ _).mp (Finset.mem_filter.mp hz).1
    have hD : ∃ w, F.boxAt x w = D := ⟨z, (Finset.mem_filter.mp hz).2⟩
    have hB : B.cells.Nonempty := ⟨z, hzB⟩
    have hqi := T.tail_ne_zero_of_piece_nonempty e i hi hB
    have hqj := T.tail_ne_zero_of_piece_nonempty e j hj hB
    have hstable (k : Fin 4) (hk : T.tails k ≠ 0) : NormalOwnerInvariant F x B k :=
      (localCatalogueFamily_normalOwnerInvariant F x R phase reach margin hexcl owner q
        hmesh hreach k (T.active_variable k hk)).mono (T.piece_subset e)
    let K := literalBoxIntersection B D
    have hKi := (hstable i hqi).intersection_full_axis D hn'
    have hKj := (hstable j hqj).intersection_full_axis D hn'
    have hzK : z ∈ K.cells := (mem_literalBoxIntersection B D z).mpr
      ⟨hzB, (Finset.mem_filter.mp hz).2 ▸ F.boxAt_contains x z⟩
    have hvalid : ∀ k, K.lower k ≤ K.upper k := fun k => (hzK k).1.trans (hzK k).2.le
    have hiWidth : runSideLengths K i = M * T.tails i := by
      unfold runSideLengths
      rw [hKi.1, hKi.2, T.piece_tail_width e i hi, Int.toNat_natCast]
    have hjWidth : runSideLengths K j = M * T.tails j := by
      unfold runSideLengths
      rw [hKj.1, hKj.2, T.piece_tail_width e j hj, Int.toNat_natCast]
    unfold actualCarrierVector
    change finiteRegionCharge P (actualCarrierFragment F x (runGeometryCells B) D) = 0
    rw [actualCarrierFragment_eq_inter F x _ hD, ← runGeometryCells_literalBoxIntersection]
    change finiteRegionCharge P (runGeometryCells K) = 0
    rw [runGeometryBox_sideLengths K hvalid, finiteRegionCharge_runGeometryBox]
    rw [hP.rectangleCharge_eq_zero_of_two_multiple_sides M hM _ i j hij
      (by rw [hiWidth]; exact dvd_mul_right M _) (by rw [hjWidth]; exact dvd_mul_right M _), mul_zero]
  · have he : actualCarrierFragment F x (runGeometryCells B) D = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change finiteRegionCharge P (actualCarrierFragment F x (runGeometryCells B) D) = 0
    simp only [he, finiteRegionCharge, Finset.sum_empty]

theorem macroVariant_core_single_or_multi {d : ℕ} (e : MacroVariant d) :
    e = (fun _ => false) ∨ (∃ i, e = runSingleVariant i) ∨
      ∃ i j, i ≠ j ∧ e i = true ∧ e j = true := by
  classical
  by_cases hn : ∃ i, e i = true
  · obtain ⟨i, hi⟩ := hn
    by_cases hm : ∃ j, j ≠ i ∧ e j = true
    · obtain ⟨j, hji, hj⟩ := hm
      exact Or.inr (Or.inr ⟨i, j, hji.symm, hi, hj⟩)
    · apply Or.inr ∘ Or.inl
      refine ⟨i, ?_⟩
      funext j
      by_cases hji : j = i
      · subst j; simp only [hi, runSingleVariant, decide_true]
      · have hj : e j = false := by
          cases he : e j
          · rfl
          · exact (hm ⟨j, hji, he⟩).elim
        simp only [hj, runSingleVariant, hji, decide_false]
  · apply Or.inl
    funext i
    cases he : e i
    · rfl
    · exact (hn ⟨i, he⟩).elim

theorem runSingleVariant_injective {d : ℕ} : Function.Injective (@runSingleVariant d) := by
  intro i j he
  have hi := congrFun he i
  exact of_decide_eq_true (by simpa only [runSingleVariant, decide_true] using hi.symm)

theorem sum_macroVariants_eq_core_add_single {d : ℕ} {A : Type*} [AddCommMonoid A]
    (charge : MacroVariant d → A)
    (hzero : ∀ e, (∃ i j, i ≠ j ∧ e i = true ∧ e j = true) → charge e = 0) :
    (∑ e : MacroVariant d, charge e) = charge (fun _ => false) + ∑ i : Fin d, charge (runSingleVariant i) := by
  classical
  let singles := (Finset.univ : Finset (Fin d)).image runSingleVariant
  let simple := insert (fun _ : Fin d => false) singles
  have hnot : (fun _ : Fin d => false) ∉ singles := by
    intro hmem
    obtain ⟨i, _, he⟩ := Finset.mem_image.mp hmem
    have hi := congrFun he i
    simp [runSingleVariant] at hi
  have hsum : (∑ e : MacroVariant d, charge e) = ∑ e ∈ simple, charge e := by
    symm
    apply Finset.sum_subset (Finset.subset_univ simple)
    intro e _ he
    apply hzero e
    rcases macroVariant_core_single_or_multi e with hcore | hsingle | hmulti
    · exact (he (Finset.mem_insert.mpr (Or.inl hcore))).elim
    · obtain ⟨i, rfl⟩ := hsingle
      exact (he (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)))).elim
    · exact hmulti
  rw [hsum, Finset.sum_insert hnot]
  congr 1
  exact Finset.sum_image (fun _ _ _ _ he => runSingleVariant_injective he)

/-- Exact compression of the entire actual incidence vector into one
compact grid carrier and at most four literal one-axis rods. -/
theorem actual_carrier_vector_core_add_rods {nearFactor gap meshBound M base h0 : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R) (reach margin : ℕ)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ k, (R k : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (T : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    {P : Finset (Box 4)} (hP : TwoAxisCondition P)
    (hM : ∀ A ∈ P, ∀ k : Fin 4, (A k : ℕ) ∣ M) :
    actualCarrierVector F x P (runGeometryCells
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family.assembledBox) =
      fun D => actualCarrierVector F x P (runGeometryCells (runGeometryBox
          (localCatalogueFamily F x R phase reach margin hexcl owner q).family.origin T.core)) D +
        ∑ i : Fin 4, actualCarrierVector F x P (runGeometryCells (T.rod i)) D := by
  classical
  rw [T.actualCarrierVector_partition F x P]
  funext D
  have h := sum_macroVariants_eq_core_add_single
    (fun e : MacroVariant 4 => actualCarrierVector F x P (runGeometryCells (T.piece e)) D) (by
      intro e he
      obtain ⟨i, j, hij, hi, hj⟩ := he
      exact actual_multi_tail_owner_charge_zero F x R phase reach margin hexcl owner q
        hmesh hreach T hP hM e i j hij hi hj D)
  simpa only [VariableRunTemplate.piece, runGeometryPiece_core,
    runGeometryPiece_single, VariableRunTemplate.rod] using h













/-- The same interval routing recovers the exact four-dimensional fragment
vector after lifting through its unaltered normal interval. -/
theorem CommonIntervalOwnerRouting.lift_balance {nearFactor gap : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {P : Finset (Box 4)} {B : HalfOpenLatticeBox 4} {i : Fin 4}
    {V : Type*} [Fintype V] {owner : V → HalfOpenLatticeBox 4}
    (T : CommonIntervalOwnerRouting F x P B i owner) (hstable : NormalOwnerInvariant F x B i)
    (L : ℕ) (hLpos : 0 < L) (hside : B.upper i = B.lower i + (L : ℤ))
    (hL : ∀ A ∈ P, (A i : ℕ) ∣ L) :
    ∀ D, (∑ E, projectedExtrusionChargeMap P i (B.lower i) L hL (T.weight E D)) -
        (∑ E, projectedExtrusionChargeMap P i (B.lower i) L hL (T.weight D E)) =
      actualCarrierVector F x P (runGeometryCells B) (owner D) := by
  have hbase : B.lower i < B.upper i := by
    rw [hside]; exact lt_add_of_pos_right _ (by exact_mod_cast hLpos)
  exact common_interval_routing_lift_balance F x P B i hstable L hLpos hside hL
    owner T.weight (T.balance (B.lower i) le_rfl hbase)

end ContinuousRectangleTilings

end

/-!
# Separating compact carriers and long face rods

A core uses at most three cut coordinates. A face rod has one cut
coordinate, one long direction, and two private lane coordinates.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

namespace HalfOpenLatticeBox







end HalfOpenLatticeBox

private theorem exists_axis_outside_small_set {s : Finset (Fin 4)} (hs : s.card ≤ 3) :
    ∃ i, i ∉ s := by
  classical
  by_contra! h
  have he : s = Finset.univ := Finset.eq_univ_of_forall h
  rw [he] at hs
  norm_num at hs

private theorem faceRods_have_separating_axis
    (face₁ run₁ face₂ run₂ : Fin 4) :
    (face₁ ≠ face₂ ∧ face₁ ≠ run₂) ∨
    ∃ i, (i ≠ face₁ ∧ i ≠ run₁) ∧ i ≠ face₂ ∧ i ≠ run₂ := by
  classical
  by_cases hface : face₁ = face₂
  · obtain ⟨i, hi⟩ := exists_axis_outside_small_set (s := {face₂, run₁, run₂})
      Finset.card_le_three
    exact Or.inr ⟨i, by simpa [hface, and_assoc, and_left_comm, and_comm] using hi⟩
  · by_cases hrun : face₁ = run₂
    · obtain ⟨i, hi⟩ := exists_axis_outside_small_set (s := {face₂, run₁, run₂})
        Finset.card_le_three
      exact Or.inr ⟨i, by simpa [hrun, and_assoc, and_left_comm, and_comm] using hi⟩
    · exact Or.inl ⟨hface, hrun⟩

/-- Any lane coordinate of the second carrier separates it from a core.
A cut coordinate of the core uses clearance; a free coordinate uses the
two distinct lane assignments. -/
theorem core_disjoint_of_lane {B C : HalfOpenLatticeBox 4}
    (cuts : Finset (Fin 4)) (lane : Fin 4)
    (hcut : lane ∈ cuts → B.SeparatedOnAxis C lane)
    (hfree : lane ∉ cuts → B.SeparatedOnAxis C lane) :
    Disjoint B.cells C.cells := by
  by_cases h : lane ∈ cuts
  · exact (hcut h).disjoint
  · exact (hfree h).disjoint

/-- Compact carriers with at most three cuts separate using the lane of
the second carrier. -/
theorem core_core_disjoint {B C : HalfOpenLatticeBox 4}
    (cuts₁ cuts₂ : Finset (Fin 4)) (hcount : cuts₂.card ≤ 3)
    (hcut : ∀ i ∈ cuts₁, i ∉ cuts₂ → B.SeparatedOnAxis C i)
    (hlane : ∀ i ∉ cuts₁, i ∉ cuts₂ → B.SeparatedOnAxis C i) :
    Disjoint B.cells C.cells := by
  obtain ⟨i, hi⟩ := exists_axis_outside_small_set hcount
  exact core_disjoint_of_lane cuts₁ i (fun h => hcut i h hi) (fun h => hlane i h hi)

/-- A core and a face rod have the same separation argument even when the
rod's literal run approaches another cut plane. -/
theorem core_rod_disjoint {B C : HalfOpenLatticeBox 4}
    (cuts : Finset (Fin 4)) (face run : Fin 4)
    (hcut : ∀ i ∈ cuts, i ≠ face → i ≠ run → B.SeparatedOnAxis C i)
    (hlane : ∀ i ∉ cuts, i ≠ face → i ≠ run → B.SeparatedOnAxis C i) :
    Disjoint B.cells C.cells := by
  classical
  obtain ⟨i, hi⟩ := exists_axis_outside_small_set (s := {face, run})
    (Finset.card_le_two.trans (by decide))
  have h : i ≠ face ∧ i ≠ run := by simpa using hi
  exact core_disjoint_of_lane cuts i (fun hi => hcut i hi h.1 h.2)
    (fun hi => hlane i hi h.1 h.2)

/-- Face rods separate either by normal clearance or by a common private
lane. In the exchanged normal/run case the common lane is still available. -/
theorem rod_rod_disjoint {B C : HalfOpenLatticeBox 4}
    (face₁ run₁ face₂ run₂ : Fin 4)
    (hface : face₁ ≠ face₂ → face₁ ≠ run₂ → B.SeparatedOnAxis C face₁)
    (hlane : ∀ i, i ≠ face₁ → i ≠ run₁ → i ≠ face₂ → i ≠ run₂ → B.SeparatedOnAxis C i) :
    Disjoint B.cells C.cells := by
  obtain ⟨hf, hr⟩ | ⟨i, ⟨hf₁, hr₁⟩, hf₂, hr₂⟩ :=
    faceRods_have_separating_axis face₁ run₁ face₂ run₂
  · exact (hface hf hr).disjoint
  · exact (hlane i hf₁ hr₁ hf₂ hr₂).disjoint









end ContinuousRectangleTilings

/-!
# Assembly of prescribed and locally filled tiles

Choose a finite tiling from the region in coordinates relative to its chart.
Using the same choice for equal normalized regions makes the resulting
assignment equivariant.
-/

set_option autoImplicit false
open scoped Topology

namespace ContinuousRectangleTilings

variable {d : ℕ} {P : Finset (Box d)}

namespace AnchoredBox





theorem translate_add (A : AnchoredBox P) (g a : Site d) :
    (A.translate a).translate g = A.translate (g + a) := by
  cases A
  simp [translate, add_assoc]











end AnchoredBox

open scoped BigOperators





namespace FiniteRegionTiling











end FiniteRegionTiling



namespace RegulatedFaceFamily



theorem mem_residualCells {nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)
    (prescribed : FreeBinaryShift d → Site d → Option (AnchoredBox P))
    (x : FreeBinaryShift d) (u v : Site d) :
    v ∈ F.residualCells prescribed x u ↔
      (F.boxAt x u).lower + v ∈ (F.boxAt x u).finsetCells ∧
      prescribed x ((F.boxAt x u).lower + v) = none := by
  classical
  simp only [residualCells, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rwa [show (F.boxAt x u).lower + (w - (F.boxAt x u).lower) = w by abel]
  · intro hv
    exact ⟨(F.boxAt x u).lower + v, hv, by abel⟩



/-- Positive local fillings of the uncovered portions of the actual
regulated boxes yield a continuous tiling with the prescribed crossing tiles. -/
theorem hasContinuousTiling_of_box_fillings {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap)
    (prescribed : FreeBinaryShift d → Site d → Option (AnchoredBox P))
    (hprescribed : ∀ x u A, prescribed x u = some A →
      u ∈ A.cells ∧ ∀ v ∈ A.cells, prescribed x v = some A)
    (hlocal : ∀ x u, ∀ᶠ y in 𝓝 x, prescribed y u = prescribed x u)
    (hshift : ∀ g x u, prescribed (shiftFree g x) (g + u) =
      (prescribed x u).map (AnchoredBox.translate g))
    (hfill : ∀ x u, prescribed x u = none →
      FiniteRegionTiling P (F.residualCells prescribed x u)) :
    HasContinuousTiling P := by
  classical
  refine hasContinuousTiling_of_residual_fillings prescribed (fun x u => (F.boxAt x u).lower)
    (F.residualCells prescribed) hprescribed ?_ hfill ?_ ?_
  · intro x u hu
    refine ⟨?_, fun v hv => ?_⟩
    · rw [F.mem_residualCells, show (F.boxAt x u).lower + (u - (F.boxAt x u).lower) = u by abel]
      exact ⟨(HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr (F.boxAt_contains x u), hu⟩
    · obtain ⟨hvB, hvpre⟩ := (F.mem_residualCells prescribed x u v).mp hv
      have he := F.boxAt_agrees_on_box x
        ((HalfOpenLatticeBox.mem_finsetCells_iff _ _).mp hvB)
      refine ⟨hvpre, congrArg HalfOpenLatticeBox.lower he, ?_⟩
      simp only [residualCells, he]
  · intro x u
    have hbox : ∀ᶠ y in 𝓝 x, F.boxAt y u = F.boxAt x u :=
      ((isOpen_discrete ({F.boxAt x u} : Set (HalfOpenLatticeBox d))).preimage
        (F.continuous_boxAt u)).mem_nhds (by simp)
    have hfin : ∀ᶠ y in 𝓝 x, ∀ v ∈ (F.boxAt x u).finsetCells,
        prescribed y v = prescribed x v :=
      (Filter.eventually_all_finset _).mpr (fun v _ => hlocal x v)
    filter_upwards [hlocal x u, hbox, hfin] with y hpre hb hf
    refine ⟨hpre, congrArg HalfOpenLatticeBox.lower hb, ?_⟩
    ext v
    rw [F.mem_residualCells, F.mem_residualCells, hb]
    exact and_congr_right fun hv => by rw [hf _ hv]
  · intro g x u
    refine ⟨hshift g x u, ?_, ?_⟩
    · exact congrArg HalfOpenLatticeBox.lower (F.boxAt_translate g x u)
    · ext v
      rw [F.mem_residualCells, F.mem_residualCells, F.boxAt_translate]
      change ((g + (F.boxAt x u).lower) + v ∈ ((F.boxAt x u).translate g).finsetCells ∧
        prescribed (shiftFree g x) ((g + (F.boxAt x u).lower) + v) = none) ↔ _
      rw [add_assoc, hshift]
      simp only [HalfOpenLatticeBox.mem_finsetCells_iff, HalfOpenLatticeBox.mem_translate_iff,
        Option.map_eq_none_iff]

end RegulatedFaceFamily



end ContinuousRectangleTilings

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

theorem sum_edge_transfer_vector {V A : Type*} [Fintype V] [DecidableEq V] [AddCommGroup A]
    (f : V → V → A) (v : V) :
    (∑ e : V × V, ((if v = e.2 then f e.1 e.2 else 0) -
      (if v = e.1 then f e.1 e.2 else 0))) = (∑ u, f u v) - (∑ u, f v u) := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_sub_distrib]
  simp





















end ContinuousRectangleTilings

end

/-!
# A local conflict palette for carrier requests

Requests at a site have ordered chart-relative descriptors. An auxiliary
box supplies the origin for grid-cell coordinates. Order the requests in
one cell by their offsets and descriptors to obtain a finite rank.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

noncomputable section

variable {d : ℕ} {κ : Type*} [LinearOrder κ]









private theorem requestGrid_remainder {N : ℕ} (hN : 0 < N) (origin p : Site d) (i : Fin d) :
    let c := requestGridOrigin N origin (requestGridCell N origin p)
    0 ≤ (p - c) i ∧ (p - c) i < (N : ℤ) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have he := Int.emod_add_mul_ediv (p i - origin i) (N : ℤ)
  have he' : (p - requestGridOrigin N origin (requestGridCell N origin p)) i =
      (p i - origin i) % (N : ℤ) := by
    change p i - (origin i + (N : ℤ) * ((p i - origin i) / (N : ℤ))) = _
    omega
  dsimp only
  rw [he']
  exact ⟨Int.emod_nonneg _ hN'.ne', Int.emod_lt_of_pos _ hN'⟩





omit [LinearOrder κ] in
private theorem requestOrderKey_injective :
    Function.Injective (requestOrderKey (d := d) (κ := κ)) := by
  intro a b h
  have he : (toLex a.1, a.2) = (toLex b.1, b.2) :=
    congrArg (ofLex : Lex (Lex (Site d) × κ) → Lex (Site d) × κ) h
  exact Prod.ext (congrArg (fun k : Lex (Site d) × κ => ofLex k.1) he)
    (congrArg Prod.snd he)



private theorem requestRank_lt_card {S : Finset (Site d × κ)} {a : Site d × κ} (ha : a ∈ S) :
    requestRank S a < S.card :=
  Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨a, ha, lt_irrefl _⟩)

private theorem requestRank_injOn (S : Finset (Site d × κ)) :
    (S : Set (Site d × κ)).InjOn (requestRank S) := by
  intro a ha b hb h
  have hlt {a b : Site d × κ} (ha : a ∈ S) (hab : requestOrderKey a < requestOrderKey b) :
      requestRank S a < requestRank S b := by
    apply Finset.card_lt_card
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun z hz => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hab⟩, ?_⟩
    intro he
    have hx : a ∈ S.filter (fun z => requestOrderKey z < requestOrderKey b) :=
      Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← he] at hx
    exact (lt_irrefl _) (Finset.mem_filter.mp hx).2
  rcases lt_trichotomy (requestOrderKey a) (requestOrderKey b) with hab | hab | hab
  · exact False.elim ((ne_of_lt (hlt ha hab)) h)
  · exact requestOrderKey_injective hab
  · exact False.elim ((ne_of_lt (hlt hb hab)) h.symm)



private theorem own_request_mem_requestCellChart {N : ℕ} (hN : 0 < N)
    (requests : Site d → Finset κ) (B : HalfOpenLatticeBox d)
    (p : Site d) (k : κ) (hp : p ∈ B.cells) (hk : k ∈ requests p) :
    let b := requestGridCell N B.lower p
    let c := requestGridOrigin N B.lower b
    (p - c, k) ∈ requestCellChart requests N B b := by
  classical
  dsimp only
  let b := requestGridCell N B.lower p
  let c := requestGridOrigin N B.lower b
  have hr (i : Fin d) : 0 ≤ (p-c) i ∧ (p-c) i < (N : ℤ) :=
    requestGrid_remainder hN B.lower p i
  have he : c + (p - c) = p := by abel
  unfold requestCellChart
  apply Finset.mem_filter.mpr
  refine ⟨(mem_requestChart requests N c _ _).mpr ⟨?_, ?_⟩, ?_⟩
  · exact (mem_latticeCube _).mpr fun i => by
      rw [abs_of_nonneg (hr i).1]
      exact (hr i).2.le
  · change k ∈ requests (c + (p - c))
    rwa [he]
  · change c + (p - c) ∈ B.cells ∧ ∀ i, 0 ≤ (p - c) i ∧ (p - c) i < (N : ℤ)
    exact ⟨he.symm ▸ hp, hr⟩



theorem requestConflictPalette_card (d L K : ℕ) :
    (requestConflictPalette d L K).card = (2 * L) ^ d * K := by
  have h : (Finset.Ico (0 : ℤ) (2 * (L : ℤ))).card = 2 * L := by
    rw [Int.card_Ico]
    omega
  simp [requestConflictPalette, Fintype.card_piFinset, h]

theorem requestConflictColor_mem_palette {N L K : ℕ} (hN : 0 < N)
    (requests : Site d → Finset κ) (B : HalfOpenLatticeBox d) (p : Site d) (k : κ)
    (hp : p ∈ B.cells) (hk : k ∈ requests p)
    (hwidth : ∀ i, B.upper i - B.lower i ≤ (2 * L * N : ℕ))
    (hdensity : ∀ c, (requestChart requests N c).card ≤ K) :
    requestConflictColor requests N B p k ∈ requestConflictPalette d L K := by
  classical
  apply Finset.mem_product.mpr
  constructor
  · apply Fintype.mem_piFinset.mpr
    intro i
    have hN' : (0 : ℤ) < N := by exact_mod_cast hN
    have hi := hp i
    have hw := hwidth i
    push_cast at hw
    change (p i - B.lower i) / (N : ℤ) ∈ Finset.Ico 0 (2 * (L : ℤ))
    apply Finset.mem_Ico.mpr
    exact ⟨Int.ediv_nonneg (by omega) hN'.le,
      (Int.ediv_lt_iff_lt_mul hN').mpr (by omega)⟩
  · apply Finset.mem_range.mpr
    let b := requestGridCell N B.lower p
    let c := requestGridOrigin N B.lower b
    change requestRank (requestCellChart requests N B b) (p - c, k) < K
    apply (requestRank_lt_card (own_request_mem_requestCellChart hN requests B p k hp hk)).trans_le
    have hsub : requestCellChart requests N B b ⊆ requestChart requests N c :=
      Finset.filter_subset _ _
    exact (Finset.card_le_card hsub).trans (hdensity c)

private theorem auxiliary_boxes_eq_of_near_same_grid {N L C : ℕ} (hN : 0 < N) (hL : C + 1 ≤ L)
    (boxes : Site d → HalfOpenLatticeBox d) (p q : Site d)
    (hstable : ∀ u v, v ∈ (boxes u).cells → boxes v = boxes u)
    (hwidth : ∀ u i, (L * N : ℕ) ≤ (boxes u).upper i - (boxes u).lower i)
    (hnear : CoordinateDistLE (C * N) p q)
    (hsame : requestGridCell N (boxes p).lower p = requestGridCell N (boxes q).lower q) :
    boxes p = boxes q := by
  let b := requestGridCell N (boxes p).lower p
  let x := requestGridOrigin N (boxes p).lower b
  let y := requestGridOrigin N (boxes q).lower b
  let w : Site d := fun i => max ((boxes p).lower i) ((boxes q).lower i)
  have hclose (i : Fin d) : |(boxes p).lower i - (boxes q).lower i| < (L * N : ℕ) := by
    have hp : 0 ≤ (p - x) i ∧ (p - x) i < (N : ℤ) :=
      requestGrid_remainder hN (boxes p).lower p i
    have hq : 0 ≤ (q - y) i ∧ (q - y) i < (N : ℤ) := by
      simpa only [← hsame] using requestGrid_remainder hN (boxes q).lower q i
    have hd : (boxes p).lower i - (boxes q).lower i =
        p i - q i - ((p - x) i - (q - y) i) := by
      simp only [Pi.sub_apply, x, y, requestGridOrigin]
      ring
    have hl : (((C + 1) * N : ℕ) : ℤ) ≤ ((L * N : ℕ) : ℤ) := by
      exact_mod_cast Nat.mul_le_mul_right N hL
    have hn := abs_le.mp (hnear i)
    push_cast at hl hn ⊢
    rw [add_mul, one_mul] at hl
    rw [hd, abs_lt]
    constructor <;> omega
  have hp : w ∈ (boxes p).cells := by
    intro i
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hclose i)
    have hw := hwidth p i
    change (boxes p).lower i ≤ max ((boxes p).lower i) ((boxes q).lower i) ∧
      max ((boxes p).lower i) ((boxes q).lower i) < (boxes p).upper i
    exact ⟨le_max_left _ _, max_lt (by omega) (by omega)⟩
  have hq : w ∈ (boxes q).cells := by
    intro i
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hclose i)
    have hw := hwidth q i
    change (boxes q).lower i ≤ max ((boxes p).lower i) ((boxes q).lower i) ∧
      max ((boxes p).lower i) ((boxes q).lower i) < (boxes q).upper i
    exact ⟨le_max_right _ _, max_lt (by omega) (by omega)⟩
  exact (hstable p w hp).symm.trans (hstable q w hq)

/-- Nearby distinct requests receive distinct colors, including requests
on different face patches. -/
theorem requestConflictColor_ne_of_near {N L C : ℕ} (hN : 0 < N) (hL : C + 1 ≤ L)
    (requests : Site d → Finset κ) (boxes : Site d → HalfOpenLatticeBox d)
    (hcontain : ∀ p, p ∈ (boxes p).cells)
    (hstable : ∀ u v, v ∈ (boxes u).cells → boxes v = boxes u)
    (hwidth : ∀ u i, (L * N : ℕ) ≤ (boxes u).upper i - (boxes u).lower i)
    {p q : Site d} {k l : κ} (hk : k ∈ requests p) (hl : l ∈ requests q)
    (hnear : CoordinateDistLE (C * N) p q) (hne : (p, k) ≠ (q, l)) :
    requestConflictColor requests N (boxes p) p k ≠ requestConflictColor requests N (boxes q) q l := by
  intro he
  have hb := congrArg Prod.fst he
  change requestGridCell N (boxes p).lower p = requestGridCell N (boxes q).lower q at hb
  have hB := auxiliary_boxes_eq_of_near_same_grid hN hL boxes p q hstable hwidth hnear hb
  rw [← hB] at hb he
  let b := requestGridCell N (boxes p).lower p
  let c := requestGridOrigin N (boxes p).lower b
  change b = requestGridCell N (boxes p).lower q at hb
  have hp := own_request_mem_requestCellChart hN requests (boxes p) p k (hcontain p) hk
  have hq := own_request_mem_requestCellChart hN requests (boxes p) q l
    (hB ▸ hcontain q) hl
  dsimp only at hq
  rw [← hb] at hq
  have hr := congrArg Prod.snd he
  change requestRank (requestCellChart requests N (boxes p) b) (p - c, k) =
    requestRank (requestCellChart requests N (boxes p) (requestGridCell N (boxes p).lower q))
      (q - requestGridOrigin N (boxes p).lower (requestGridCell N (boxes p).lower q), l) at hr
  rw [← hb] at hr
  have he' : (p - c, k) = (q - c, l) :=
    requestRank_injOn _ hp hq hr
  have hpq : p - c = q - c := congrArg Prod.fst he'
  have hkl : k = l := congrArg Prod.snd he'
  exact hne (Prod.ext (sub_left_inj.mp hpq) hkl)

/-- The color at `p` needs its own auxiliary box and only requests
within distance `N` of `p`. -/
theorem requestConflictColor_eq_of_local_agreement {N : ℕ} (hN : 0 < N)
    {requests other : Site d → Finset κ} {B D : HalfOpenLatticeBox d}
    (p : Site d) (k : κ) (hBD : B = D)
    (h : ∀ q, CoordinateDistLE N q p → requests q = other q) :
    requestConflictColor requests N B p k = requestConflictColor other N D p k := by
  subst D
  let b := requestGridCell N B.lower p
  let c := requestGridOrigin N B.lower b
  have he : requestCellChart requests N B b = requestCellChart other N B b := by
    ext a
    obtain ⟨z, l⟩ := a
    simp only [requestCellChart, Finset.mem_filter, mem_requestChart]
    change
      (z ∈ latticeCube d N ∧ l ∈ requests (c + z)) ∧
          ((c + z) ∈ B.cells ∧ ∀ i, 0 ≤ z i ∧ z i < (N : ℤ)) ↔
      (z ∈ latticeCube d N ∧ l ∈ other (c + z)) ∧
          ((c + z) ∈ B.cells ∧ ∀ i, 0 ≤ z i ∧ z i < (N : ℤ))
    by_cases hz : ∀ i, 0 ≤ z i ∧ z i < (N : ℤ)
    · have hdist : CoordinateDistLE N (c + z) p := by
        intro i
        have hp : 0 ≤ (p-c) i ∧ (p-c) i < (N : ℤ) := requestGrid_remainder hN B.lower p i
        have hi := hz i
        simp only [Pi.sub_apply, Pi.add_apply] at hp ⊢
        rw [abs_le]
        constructor <;> omega
      rw [h _ hdist]
    · simp [hz]
  change (b, requestRank (requestCellChart requests N B b) (p - c, k)) =
    (b, requestRank (requestCellChart other N B b) (p - c, k))
  rw [he]

/-- Translating the boxes and requests leaves the chosen color unchanged. -/
theorem requestConflictColor_translate (N : ℕ) (g : Site d)
    (requests shifted : Site d → Finset κ) (hreq : ∀ q, shifted (g + q) = requests q)
    (B : HalfOpenLatticeBox d) (p : Site d) (k : κ) :
    requestConflictColor shifted N (B.translate g) (g + p) k =
      requestConflictColor requests N B p k := by
  let b := requestGridCell N B.lower p
  let c := requestGridOrigin N B.lower b
  have hb : requestGridCell N (B.translate g).lower (g + p) = b := by
    have he : g + p - (g + B.lower) = p - B.lower := by abel
    exact funext fun i => congrArg (fun z : Site d => z i / (N : ℤ)) he
  have hc : requestGridOrigin N (B.translate g).lower b = g + c := by
    funext i
    simp [requestGridOrigin, HalfOpenLatticeBox.translate, c, add_assoc]
  have he : requestCellChart shifted N (B.translate g) b = requestCellChart requests N B b := by
    ext a
    obtain ⟨z, l⟩ := a
    simp only [requestCellChart, Finset.mem_filter, mem_requestChart, hc, add_assoc]
    rw [hreq (c + z), HalfOpenLatticeBox.mem_translate_iff]
  have hsub : (g + p) - (g + c) = p - c := by abel
  unfold requestConflictColor
  dsimp only
  rw [hb, hc, he, hsub]

/-- Pointwise continuous request lists and a continuous auxiliary box
give a locally constant color. -/
theorem isLocallyConstant_requestConflictColor {X : Type*} [TopologicalSpace X]
    {N : ℕ} (hN : 0 < N) (requests : X → Site d → Finset κ)
    (boxes : X → Site d → HalfOpenLatticeBox d)
    (hreq : ∀ q, IsLocallyConstant (fun x => requests x q))
    (hbox : ∀ q, Continuous (fun x => boxes x q)) (p : Site d) (k : κ) :
    IsLocallyConstant (fun x => requestConflictColor (requests x) N (boxes x p) p k) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  let W := (latticeCube d N).image (fun z => p + z)
  let U := {y | boxes y p = boxes x p} ∩ ⋂ q ∈ W, {y | requests y q = requests x q}
  have hb : IsLocallyConstant (fun y => boxes y p) :=
    (IsLocallyConstant.iff_continuous _).mpr (hbox p)
  refine ⟨U, (hb.isOpen_fiber _).inter
    (isOpen_biInter_finset fun q _ => (hreq q).isOpen_fiber _),
    ⟨rfl, Set.mem_iInter₂.mpr (fun _ _ => rfl)⟩, ?_⟩
  intro y hy
  apply requestConflictColor_eq_of_local_agreement hN p k hy.1
  intro q hq
  have hz : q - p ∈ latticeCube d N := (coordinateDistLE_iff_sub_mem_cube _ _).mp hq
  have hqW : q ∈ W := Finset.mem_image.mpr ⟨q - p, hz, by abel⟩
  exact Set.mem_iInter₂.mp hy.2 q hqW



private theorem auxiliaryInterval_spec {s lo hi p : ℤ} (hs : 0 < s) (hw : s ≤ hi - lo)
    (hp : lo ≤ p ∧ p < hi) :
    let A := auxiliaryInterval s lo hi p
    (lo ≤ A.1 ∧ A.1 ≤ p ∧ p < A.2 ∧ A.2 ≤ hi) ∧
    (s ≤ A.2 - A.1 ∧ A.2 - A.1 < 2 * s) ∧
    ∀ q, A.1 ≤ q → q < A.2 → auxiliaryInterval s lo hi q = A := by
  dsimp only
  let n := (hi - lo) / s
  let u := (p - lo) / s
  let k := min u (n - 1)
  let a := lo + s * k
  have hn : 1 ≤ n := (Int.le_ediv_iff_mul_le hs).mpr (by simpa using hw)
  have hu : 0 ≤ u := Int.ediv_nonneg (by omega) hs.le
  have hk0 : 0 ≤ k := le_min hu (by omega)
  have hkn : k ≤ n - 1 := min_le_right _ _
  have hku : k ≤ u := min_le_left _ _
  have heL := Int.emod_add_mul_ediv (hi - lo) s
  change (hi - lo) % s + s * n = hi - lo at heL
  have hremL := Int.emod_nonneg (hi - lo) hs.ne'
  have hremL' := Int.emod_lt_of_pos (hi - lo) hs
  have heP := Int.emod_add_mul_ediv (p - lo) s
  change (p - lo) % s + s * u = p - lo at heP
  have hremP := Int.emod_nonneg (p - lo) hs.ne'
  have hremP' := Int.emod_lt_of_pos (p - lo) hs
  have hal : lo ≤ a := le_add_of_nonneg_right (mul_nonneg hs.le hk0)
  have hap : a ≤ p := by
    have h := mul_le_mul_of_nonneg_left hku hs.le
    change lo + s * k ≤ p
    omega
  have hq (q : ℤ) (haq : a ≤ q) : k ≤ (q - lo) / s := by
    apply (Int.le_ediv_iff_mul_le hs).mpr
    rw [mul_comm]
    change lo + s * k ≤ q at haq
    omega
  change (lo ≤ a ∧ a ≤ p ∧ p < (if k = n - 1 then hi else a + s) ∧
      (if k = n - 1 then hi else a + s) ≤ hi) ∧
    (s ≤ (if k = n - 1 then hi else a + s) - a ∧
      (if k = n - 1 then hi else a + s) - a < 2 * s) ∧
    ∀ q, a ≤ q → q < (if k = n - 1 then hi else a + s) →
      auxiliaryInterval s lo hi q = (a, if k = n - 1 then hi else a + s)
  by_cases hlast : k = n - 1
  · rw [if_pos hlast]
    have he : s * n = s * k + s := by rw [hlast, mul_sub, mul_one]; omega
    have hw' : s ≤ hi - a ∧ hi - a < 2 * s := by
      change s ≤ hi - (lo + s * k) ∧ hi - (lo + s * k) < 2 * s
      constructor <;> omega
    refine ⟨⟨hal, hap, hp.2, le_rfl⟩, hw', fun q haq _ => ?_⟩
    have hidx : min ((q - lo) / s) (n - 1) = k :=
      (min_eq_right (hlast ▸ hq q haq)).trans hlast.symm
    simp only [auxiliaryInterval]
    change (lo + s * min ((q - lo) / s) (n - 1), _) = _
    rw [hidx, if_pos hlast]
  · rw [if_neg hlast]
    have hku' : k = u := by
      rcases le_total u (n - 1) with h | h
      · exact min_eq_left h
      · exact (hlast (min_eq_right h)).elim
    have hp' : p < a + s := by
      change p < lo + s * k + s
      rw [hku']
      omega
    have hhi : a + s ≤ hi := by
      have h := mul_le_mul_of_nonneg_left (show k + 1 ≤ n by omega) hs.le
      rw [mul_add, mul_one] at h
      change lo + s * k + s ≤ hi
      omega
    refine ⟨⟨hal, hap, hp', hhi⟩, ⟨by omega, by omega⟩, fun q haq hqa => ?_⟩
    have hupper : (q - lo) / s < k + 1 := by
      apply (Int.ediv_lt_iff_lt_mul hs).mpr
      rw [add_mul, one_mul, mul_comm k s]
      change q < lo + s * k + s at hqa
      omega
    have heq : (q - lo) / s = k := by have := hq q haq; omega
    have hidx : min ((q - lo) / s) (n - 1) = k := by rw [heq, min_eq_left hkn]
    simp only [auxiliaryInterval]
    change (lo + s * min ((q - lo) / s) (n - 1), _) = _
    rw [hidx, if_neg hlast]

private theorem auxiliaryInterval_translate (s g lo hi p : ℤ) :
    auxiliaryInterval s (g + lo) (g + hi) (g + p) =
      (g + (auxiliaryInterval s lo hi p).1, g + (auxiliaryInterval s lo hi p).2) := by
  unfold auxiliaryInterval
  rw [show g + hi - (g + lo) = hi - lo by omega, show g + p - (g + lo) = p - lo by omega]
  dsimp only
  split <;> simp_all [add_assoc]



/-- The existing continuous regulated partition can be refined to widths
between `s` and `2*s` using the lower corner of each regulated box. -/
theorem exists_continuous_requestAuxiliaryBoxes (d s : ℕ) (hs : 0 < s) :
    ∃ boxes : FreeBinaryShift d → Site d → HalfOpenLatticeBox d,
      (∀ p, Continuous (fun x => boxes x p)) ∧
      (∀ x p, p ∈ (boxes x p).cells) ∧
      (∀ x p q, q ∈ (boxes x p).cells → boxes x q = boxes x p) ∧
      (∀ g x p, boxes (shiftFree g x) (g + p) = (boxes x p).translate g) ∧
      (∀ x p i, (s : ℤ) ≤ (boxes x p).upper i - (boxes x p).lower i ∧
        (boxes x p).upper i - (boxes x p).lower i ≤ (2 * s : ℕ)) := by
  obtain ⟨_, _, boxes, hcontinuous, hcontain, hstable, htranslate, hwidth, _⟩ :=
    exists_regulatedCoarsePartition d 0 s
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  let aux (x : FreeBinaryShift d) (p : Site d) := subdivideAuxiliaryBox s (boxes x p) p
  have hspec (x : FreeBinaryShift d) (p : Site d) (i : Fin d) :=
    auxiliaryInterval_spec hs' (hwidth x p i).1.le (hcontain x p i)
  refine ⟨aux, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    have hc : Continuous (fun B : HalfOpenLatticeBox d => subdivideAuxiliaryBox s B p) :=
      continuous_of_discreteTopology
    exact hc.comp (hcontinuous p)
  · exact fun x p i => ⟨(hspec x p i).1.2.1, (hspec x p i).1.2.2.1⟩
  · intro x p q hq
    have hq' : q ∈ (boxes x p).cells := fun i =>
      ⟨(hspec x p i).1.1.trans (hq i).1, (hq i).2.trans_le (hspec x p i).1.2.2.2⟩
    have h (i : Fin d) := (hspec x p i).2.2 (q i) (hq i).1 (hq i).2
    change subdivideAuxiliaryBox s (boxes x q) q = subdivideAuxiliaryBox s (boxes x p) p
    rw [hstable x p q hq']
    exact HalfOpenLatticeBox.ext (funext fun i => congrArg Prod.fst (h i))
      (funext fun i => congrArg Prod.snd (h i))
  · intro g x p
    change subdivideAuxiliaryBox s (boxes (shiftFree g x) (g + p)) (g + p) = _
    rw [htranslate]
    have h (i : Fin d) :=
      auxiliaryInterval_translate (s : ℤ) (g i) ((boxes x p).lower i) ((boxes x p).upper i) (p i)
    exact HalfOpenLatticeBox.ext (funext fun i => congrArg Prod.fst (h i))
      (funext fun i => congrArg Prod.snd (h i))
  · intro x p i
    exact ⟨(hspec x p i).2.1.1, by exact_mod_cast (hspec x p i).2.1.2.le⟩

/-- Actual continuous equivariant conflict coloring of request lists with
bounded density. Only the density and interaction factor enter the palette
size. The auxiliary partition is constructed on the free shift. -/
theorem exists_continuous_requestConflictColoring {N L C K : ℕ}
    (hN : 0 < N) (hL : C + 1 ≤ L)
    (requests : FreeBinaryShift d → Site d → Finset κ)
    (hreq : ∀ p, IsLocallyConstant (fun x => requests x p))
    (htranslate : ∀ g x p, requests (shiftFree g x) (g + p) = requests x p)
    (hdensity : ∀ x p, (requestChart (requests x) N p).card ≤ K) :
    ∃ color : FreeBinaryShift d → Site d → κ → Site d × ℕ,
      (∀ p k, IsLocallyConstant (fun x => color x p k)) ∧
      (∀ g x p k, color (shiftFree g x) (g + p) k = color x p k) ∧
      (∀ x p k, k ∈ requests x p → color x p k ∈ requestConflictPalette d L K) ∧
      (∀ x p q k l, k ∈ requests x p → l ∈ requests x q →
        CoordinateDistLE (C * N) p q → (p, k) ≠ (q, l) → color x p k ≠ color x q l) := by
  have hLp : 0 < L := by omega
  obtain ⟨boxes, hcont, hcontain, hstable, hboxTranslate, hwidth⟩ :=
    exists_continuous_requestAuxiliaryBoxes d (L * N) (Nat.mul_pos hLp hN)
  let color (x : FreeBinaryShift d) (p : Site d) (k : κ) :=
    requestConflictColor (requests x) N (boxes x p) p k
  refine ⟨color, isLocallyConstant_requestConflictColor hN requests boxes hreq hcont, ?_, ?_, ?_⟩
  · intro g x p k
    change requestConflictColor (requests (shiftFree g x)) N (boxes (shiftFree g x) (g + p))
      (g + p) k = _
    rw [hboxTranslate]
    exact requestConflictColor_translate N g (requests x) (requests (shiftFree g x))
      (htranslate g x) (boxes x p) p k
  · intro x p k hk
    apply requestConflictColor_mem_palette hN (requests x) (boxes x p) p k (hcontain x p) hk
    · intro i
      simpa only [Nat.mul_assoc] using (hwidth x p i).2
    · exact hdensity x
  · intro x p q k l hk hl hnear hne
    exact requestConflictColor_ne_of_near hN hL (requests x) (boxes x)
      (hcontain x) (hstable x) (fun u i => (hwidth x u i).1) hk hl hnear hne

end

end ContinuousRectangleTilings

/-!
# Global coordinate separation of positive run carriers

The actual coarse chart controls request density. If two placed carriers
meet, their negative-owner lower corners are nearby. Regulated endpoint
separation then handles different base levels, while the conflict palette
handles requests at the same base level.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators

/-- Requests anchored at canonical actual owner lower corners have
bounded density by actual coarse-chart packing. -/
theorem actual_owner_requestChart_card_le {d nearFactor gap : ℕ} {κ : Type*} [LinearOrder κ]
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (requests : Site d → Finset κ) (K : ℕ)
    (hcanonical : ∀ p, (requests p).Nonempty → (F.boxAt x p).lower = p)
    (hcount : ∀ p, (requests p).card ≤ K) (center : Site d) :
    (requestChart requests F.scale center).card ≤ actualCoarseChartBound d 1 * K := by
  classical
  let S := (latticeCube d F.scale).filter (fun z => (requests (center + z)).Nonempty)
  have hScard : S.card ≤ actualCoarseChartBound d 1 := by
    have hc := Finset.card_le_card_of_injOn (fun z => F.boxAt x (center + z))
      (s := S) (t := nearbyAssignedBoxes F x 1 center) (by
        intro z hz
        have hz' := (Finset.mem_filter.mp hz).1
        apply nearbyAssignedBoxes_mem F x 1 center (center + z)
        intro i
        simpa only [Nat.one_mul, Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube z).mp hz' i) (by
        intro z hz w hw he
        have hz' := hcanonical (center + z) (Finset.mem_filter.mp hz).2
        have hw' := hcanonical (center + w) (Finset.mem_filter.mp hw).2
        exact add_left_cancel (hz'.symm.trans ((congrArg HalfOpenLatticeBox.lower he).trans hw')))
    exact hc.trans (nearbyAssignedBoxes_card_le F x 1 center)
  calc
    (requestChart requests F.scale center).card ≤
        ∑ z ∈ latticeCube d F.scale, (requests (center + z)).card := by
      unfold requestChart
      have hc : ((latticeCube d F.scale).biUnion (fun z => (requests (center + z)).map
          ⟨fun k => (z, k), fun _ _ h => congrArg Prod.snd h⟩)).card ≤
          ∑ z ∈ latticeCube d F.scale, ((requests (center + z)).map
            ⟨fun k => (z, k), fun _ _ h => congrArg Prod.snd h⟩).card := Finset.card_biUnion_le
      simpa only [Finset.card_map] using hc
    _ = ∑ z ∈ S, (requests (center + z)).card := by
      symm
      exact Finset.sum_filter_of_ne (fun z _ hne => Finset.card_pos.mp (Nat.pos_of_ne_zero hne))
    _ ≤ ∑ _z ∈ S, K := Finset.sum_le_sum (fun z _ => hcount (center + z))
    _ = S.card * K := by simp
    _ ≤ _ := Nat.mul_le_mul_right K hScard

/-- Once actual request descriptors are locally constant and equivariant,
their conflict coloring needs no additional neighbor-count hypothesis. -/
theorem exists_continuous_actual_owner_request_coloring
    {d nearFactor gap : ℕ} {κ : Type*} [LinearOrder κ]
    (F : RegulatedFaceFamily d nearFactor gap) (C L K : ℕ) (hL : C + 1 ≤ L)
    (requests : FreeBinaryShift d → Site d → Finset κ)
    (hreq : ∀ p, IsLocallyConstant (fun x => requests x p))
    (htranslate : ∀ g x p, requests (shiftFree g x) (g + p) = requests x p)
    (hcanonical : ∀ x p, (requests x p).Nonempty → (F.boxAt x p).lower = p)
    (hcount : ∀ x p, (requests x p).card ≤ K) :
    ∃ color : FreeBinaryShift d → Site d → κ → Site d × ℕ,
      (∀ p k, IsLocallyConstant (fun x => color x p k)) ∧
      (∀ g x p k, color (shiftFree g x) (g + p) k = color x p k) ∧
      (∀ x p k, k ∈ requests x p →
        color x p k ∈ requestConflictPalette d L (actualCoarseChartBound d 1 * K)) ∧
      (∀ x p q k l, k ∈ requests x p → l ∈ requests x q →
        CoordinateDistLE (C * F.scale) p q → (p, k) ≠ (q, l) → color x p k ≠ color x q l) := by
  apply exists_continuous_requestConflictColoring F.scale_pos hL requests hreq htranslate
  exact fun x p => actual_owner_requestChart_card_le F x (requests x) K (hcanonical x) (hcount x) p















namespace GlobalRunCarrier

variable {nearFactor gap slots extent clearance pitch guard : ℕ}
  {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}







end GlobalRunCarrier







theorem finitePaletteIndex_lt {α : Type*} (palette : Finset α) {a : α} (ha : a ∈ palette) :
    finitePaletteIndex palette a < palette.card := by
  classical
  unfold finitePaletteIndex
  rw [dif_pos ha]
  simpa only [Fintype.card_coe] using (Fintype.equivFin ↥palette ⟨a, ha⟩).isLt

theorem finitePaletteIndex_injOn {α : Type*} (palette : Finset α) :
    Set.InjOn (finitePaletteIndex palette) (palette : Set α) := by
  classical
  intro a ha b hb he
  change a ∈ palette at ha
  change b ∈ palette at hb
  unfold finitePaletteIndex at he
  rw [dif_pos ha, dif_pos hb] at he
  exact congrArg Subtype.val ((Fintype.equivFin ↥palette).injective (Fin.ext he))











theorem exists_continuous_actual_owner_slot_coloring
    {d nearFactor gap : ℕ} {κ : Type*} [LinearOrder κ]
    (F : RegulatedFaceFamily d nearFactor gap) (C L K : ℕ) (hL : C + 1 ≤ L)
    (requests : FreeBinaryShift d → Site d → Finset κ)
    (hreq : ∀ p, IsLocallyConstant (fun x => requests x p))
    (htranslate : ∀ g x p, requests (shiftFree g x) (g + p) = requests x p)
    (hcanonical : ∀ x p, (requests x p).Nonempty → (F.boxAt x p).lower = p)
    (hcount : ∀ x p, (requests x p).card ≤ K) :
    ∃ color : FreeBinaryShift d → Site d → κ → ℕ,
      (∀ p k, IsLocallyConstant (fun x => color x p k)) ∧
      (∀ g x p k, color (shiftFree g x) (g + p) k = color x p k) ∧
      (∀ x p k, k ∈ requests x p → color x p k < (2 * L) ^ d * (actualCoarseChartBound d 1 * K)) ∧
      (∀ x p q k l, k ∈ requests x p → l ∈ requests x q →
        CoordinateDistLE (C * F.scale) p q → (p, k) ≠ (q, l) → color x p k ≠ color x q l) := by
  obtain ⟨color, hlocal, hshift, hpalette, hnear⟩ :=
    exists_continuous_actual_owner_request_coloring F C L K hL requests hreq htranslate hcanonical hcount
  let palette := requestConflictPalette d L (actualCoarseChartBound d 1 * K)
  refine ⟨fun x p k => finitePaletteIndex palette (color x p k), ?_, ?_, ?_, ?_⟩
  · intro p k
    exact (hlocal p k).comp (finitePaletteIndex palette)
  · intro g x p k
    exact congrArg (finitePaletteIndex palette) (hshift g x p k)
  · intro x p k hk
    have h := finitePaletteIndex_lt palette (hpalette x p k hk)
    simpa only [palette, requestConflictPalette_card] using h
  · intro x p q k l hk hl hdist hne he
    apply hnear x p q k l hk hl hdist hne
    exact finitePaletteIndex_injOn palette (hpalette x p k hk) (hpalette x q l hl) he







/-- The additional directed transfer endpoint is selected from the same
real source-owner chart. Its count is derived from actual packing. -/
theorem incomingRunTransferLabel_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin A : ℕ) (target : Site d)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale) :
    Fintype.card (IncomingRunTransferLabel F x R phase reach margin target) ≤ incomingRunTransferLoadBound d A := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _label : IncomingInterfaceLabel F x R phase reach margin target,
        actualCoarseChartBound d (4 + A) := by
      apply Finset.sum_le_sum
      intro label _
      rw [Fintype.card_coe]
      exact F.actualWitnessChart_card_le x R phase reach 4 A
        (ownerProfileOrigins (actualOwnerIndexDomain F x R phase label.1.val.lower)) label.1.val.lower
        (actual_owner_profile_origins_near F x R phase label.1.val.lower hscale) hreach
    _ = Fintype.card (IncomingInterfaceLabel F x R phase reach margin target) *
        actualCoarseChartBound d (4 + A) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (incomingInterfaceLabel_card_le F x R phase reach margin A target hscale hreach)







end ContinuousRectangleTilings

end

/-!
# Relative actual coarse charts and coherent local request selection

The actual coarse boxes in a fixed physical window have a finite relative
code. The code is locally constant and invariant under joint translation
of the input and its anchor. Choices made once per realized code therefore
inherit both properties, provided their validity depends on that code.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical





























theorem relativeBoxEndpoints_injective {d : ℕ} (anchor : Site d) :
    Function.Injective (relativeBoxEndpoints anchor) := by
  intro B C he
  apply HalfOpenLatticeBox.ext
  · have h := congrArg (fun z : Site d × Site d => z.1 + anchor) he
    simpa only [relativeBoxEndpoints, sub_add_cancel] using h
  · have h := congrArg (fun z : Site d × Site d => z.2 + anchor) he
    simpa only [relativeBoxEndpoints, sub_add_cancel] using h





theorem incomingRunRelativeDescriptor_injective {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reach margin : ℕ) (target : Site d) :
    Function.Injective (incomingRunRelativeDescriptor F x R phase reach margin target) := by
  intro a b he
  rcases a with ⟨⟨sa, qa, da, ka⟩, ea⟩
  rcases b with ⟨⟨sb, qb, db, kb⟩, eb⟩
  have hs : sa = sb := by
    apply Subtype.ext
    apply relativeBoxEndpoints_injective target
    exact congrArg Prod.fst he
  cases hs
  have hq : qa = qb := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      apply Fin.ext
      exact congrFun (congrArg (fun z : ActualRunRelativeDescriptor d => z.2.1.1) he) i
    · funext i
      apply Fin.ext
      exact congrFun (congrArg (fun z : ActualRunRelativeDescriptor d => z.2.1.2) he) i
  have hd : da = db := by
    apply Subtype.ext
    apply relativeBoxEndpoints_injective target
    exact congrArg (fun z : ActualRunRelativeDescriptor d => z.2.2.1) he
  have hk : ka = kb := congrArg (fun z : ActualRunRelativeDescriptor d => z.2.2.2.1) he
  have ht : ea = eb := by
    apply Subtype.ext
    apply relativeBoxEndpoints_injective target
    exact congrArg (fun z : ActualRunRelativeDescriptor d => z.2.2.2.2) he
  cases hq
  cases hd
  cases hk
  cases ht
  rfl





























































theorem allPhaseIncomingRunDescriptor_injective {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin : ℕ) (target : Site d) :
    Function.Injective (allPhaseIncomingRunDescriptor F x R reach margin target) := by
  rintro ⟨phase, label⟩ ⟨phase', label'⟩ he
  have hp : phase = phase' := relativeRunPhase_injective R target (congrArg Prod.fst he)
  cases hp
  have hl : label = label' := incomingRunRelativeDescriptor_injective F x R phase reach margin target
    (congrArg Prod.snd he)
  cases hl
  rfl



theorem allPhaseIncomingRunCode_injective {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin : ℕ) (target : Site d) :
    Function.Injective (allPhaseIncomingRunCode F x R reach margin target) := by
  intro a b he
  exact allPhaseIncomingRunDescriptor_injective F x R reach margin target (Encodable.encode_injective he)

theorem allPhaseIncomingRunLabel_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin A : ℕ) (target : Site d)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale) :
    Fintype.card (AllPhaseIncomingRunLabel F x R reach margin target) ≤
      volume R * incomingRunTransferLoadBound d A := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _phase : Offset R, incomingRunTransferLoadBound d A :=
      Finset.sum_le_sum (fun phase _ => incomingRunTransferLabel_card_le F x R phase reach margin A target hscale hreach)
    _ = _ := by simp [Offset, volume, Fintype.card_pi]





theorem selectedAllPhaseRunCodes_card {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin : ℕ) (target : Site d)
    (active : AllPhaseIncomingRunLabel F x R reach margin target → Prop) :
    (selectedAllPhaseRunCodes F x R reach margin target active).card =
      ((Finset.univ : Finset (AllPhaseIncomingRunLabel F x R reach margin target)).filter active).card :=
  Finset.card_image_of_injective _ (allPhaseIncomingRunCode_injective F x R reach margin target)

theorem selectedAllPhaseRunCodes_card_le {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (reach margin A : ℕ) (target : Site d)
    (active : AllPhaseIncomingRunLabel F x R reach margin target → Prop)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale) :
    (selectedAllPhaseRunCodes F x R reach margin target active).card ≤
      volume R * incomingRunTransferLoadBound d A := by
  rw [selectedAllPhaseRunCodes_card]
  exact (Finset.card_filter_le _ _).trans (by
    simpa only [Finset.card_univ] using allPhaseIncomingRunLabel_card_le F x R reach margin A target hscale hreach)

end ContinuousRectangleTilings

end

/-!
# Physical transport of actual run-request charts

Matching normalized coarse charts determine literal translated owner
boxes. Macro phases translate with their Euclidean index carry, so the
same physical certificates can be reused without absolute-coordinate
choices.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical









theorem nearbyAssignedBoxes_transport {d nearFactor gap L A : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (hL : A * F.scale ≤ L) :
    nearbyAssignedBoxes F y A q =
      (nearbyAssignedBoxes F x A p).image (fun B => B.translate (q - p)) := by
  ext B
  constructor
  · intro hB
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨delta, hd, rfl⟩ := Finset.mem_image.mp hw
    have hdL : delta ∈ latticeCube d L := by
      apply (mem_latticeCube delta).mpr
      intro i
      exact ((mem_latticeCube delta).mp hd i).trans (by exact_mod_cast hL)
    refine Finset.mem_image.mpr ⟨F.boxAt x (p + delta), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨p + delta, Finset.mem_image.mpr ⟨delta, hd, rfl⟩, rfl⟩
    · exact (normalizedCoarseChartCode_box_transport F he hdL).symm
  · intro hB
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨delta, hd, rfl⟩ := Finset.mem_image.mp hw
    have hdL : delta ∈ latticeCube d L := by
      apply (mem_latticeCube delta).mpr
      intro i
      exact ((mem_latticeCube delta).mp hd i).trans (by exact_mod_cast hL)
    rw [← normalizedCoarseChartCode_box_transport F he hdL]
    exact Finset.mem_image.mpr ⟨q + delta, Finset.mem_image.mpr ⟨delta, hd, rfl⟩, rfl⟩



















































theorem nearbyAssignedBoxes_lower_near {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ) (center : Site d)
    {B : HalfOpenLatticeBox d} (hB : B ∈ nearbyAssignedBoxes F x A center) :
    CoordinateDistLE ((A+3)*F.scale) B.lower center := by
  obtain ⟨w, hw, hwB⟩ := Finset.mem_image.mp hB
  obtain ⟨delta, hd, rfl⟩ := Finset.mem_image.mp hw
  have hlow : (F.boxAt x (center+delta)).lower ∈ (F.boxAt x (center+delta)).cells := by
    intro i
    have hwidth := (F.boxAt_width x (center+delta) i).1
    exact ⟨le_rfl, by have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _; omega⟩
  have hc : CoordinateDistLE (A*F.scale) (center+delta) center := by
    intro i
    simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube delta).mp hd i
  have h := (actual_coarse_site_near_reference F x (center+delta) hlow).triangle hc
  rw [hwB] at h
  simpa only [show 3*F.scale + A*F.scale = (A+3)*F.scale by ring] using h

theorem relativeBoxEndpoints_transport {d : ℕ} (B : HalfOpenLatticeBox d) (p q : Site d) :
    relativeBoxEndpoints q (B.translate (q-p)) = relativeBoxEndpoints p B := by
  apply Prod.ext <;> funext i
  all_goals simp only [relativeBoxEndpoints, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.sub_apply]; omega

theorem exists_incomingRunLabel_transport {d nearFactor gap L reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (R : Box d) (phase : Offset R) (margin : ℕ)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hL : reach + 12 * F.scale ≤ L)
    (hx : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hy : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt y) R (translateRunPhase R (q-p) phase) reach margin))
    (label : IncomingRunTransferLabel F x R phase reach margin p) :
    ∃ label' : IncomingRunTransferLabel F y R (translateRunPhase R (q-p) phase) reach margin q,
      incomingRunRelativeDescriptor F y R (translateRunPhase R (q-p) phase) reach margin q label' =
        incomingRunRelativeDescriptor F x R phase reach margin p label := by
  rcases label with ⟨⟨source, joint, firstSlot, kind⟩, dest⟩
  have hnear := nearbyAssignedBoxes_lower_near F x 5 p source.property
  have hwindow : reach + 4 * F.scale + (5+3)*F.scale ≤ L := by omega
  have hchart := localWitnessBoxes_transport_of_normalized_code F he R phase source.val.lower hmesh hnear hwindow
  obtain ⟨joint', hjoint⟩ := exists_actualOwnerJointLabel_transport F he R phase margin source.val.lower hmesh
    hnear hwindow hx hy joint
  have hsource : source.val.translate (q-p) ∈ nearbyAssignedBoxes F y 5 q := by
    rw [nearbyAssignedBoxes_transport F he (by omega)]
    exact Finset.mem_image.mpr ⟨source.val, source.property, rfl⟩
  have hfrom : firstSlot.val.translate (q-p) ∈ localWitnessBoxes F y R (translateRunPhase R (q-p) phase) reach
      (q-p+source.val.lower) := by
    rw [hchart]
    exact Finset.mem_image.mpr ⟨firstSlot.val, firstSlot.property, rfl⟩
  have hdest : dest.val.translate (q-p) ∈ localWitnessBoxes F y R (translateRunPhase R (q-p) phase) reach
      (q-p+source.val.lower) := by
    rw [hchart]
    exact Finset.mem_image.mpr ⟨dest.val, dest.property, rfl⟩
  let label' : IncomingRunTransferLabel F y R (translateRunPhase R (q-p) phase) reach margin q :=
    ⟨⟨⟨source.val.translate (q-p), hsource⟩, joint', ⟨firstSlot.val.translate (q-p), hfrom⟩, kind⟩,
      ⟨dest.val.translate (q-p), hdest⟩⟩
  refine ⟨label', ?_⟩
  change (relativeBoxEndpoints q (source.val.translate (q-p)), jointLabelRankCode joint'.val,
      relativeBoxEndpoints q (firstSlot.val.translate (q-p)), kind, relativeBoxEndpoints q (dest.val.translate (q-p))) = _
  rw [relativeBoxEndpoints_transport, hjoint, relativeBoxEndpoints_transport, relativeBoxEndpoints_transport]
  rfl

theorem exists_allPhaseIncomingRunLabel_transport {d nearFactor gap L reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (R : Box d) (margin : ℕ) (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hL : reach + 12*F.scale ≤ L)
    (hx : ∀ phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hy : ∀ phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt y) R phase reach margin))
    (label : AllPhaseIncomingRunLabel F x R reach margin p) :
    ∃ label' : AllPhaseIncomingRunLabel F y R reach margin q,
      allPhaseIncomingRunCode F y R reach margin q label' = allPhaseIncomingRunCode F x R reach margin p label := by
  rcases label with ⟨phase, label⟩
  obtain ⟨label', heq⟩ := exists_incomingRunLabel_transport F he R phase margin hmesh hL (hx phase) (hy _) label
  refine ⟨⟨translateRunPhase R (q-p) phase, label'⟩, ?_⟩
  apply congrArg Encodable.encode
  apply Prod.ext
  · change relativeRunPhase R (translateRunPhase R (q-p) phase) q = relativeRunPhase R phase p
    simpa only [sub_add_cancel] using relativeRunPhase_translate R (q-p) p phase
  · exact heq

theorem allPhaseRunCodes_congr_of_normalized_code {d nearFactor gap L reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (R : Box d) (margin : ℕ) (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hL : reach + 12*F.scale ≤ L)
    (hx : ∀ phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hy : ∀ phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt y) R phase reach margin)) :
    selectedAllPhaseRunCodes F y R reach margin q (fun _ => True) =
      selectedAllPhaseRunCodes F x R reach margin p (fun _ => True) := by
  ext code
  constructor
  · intro hc
    obtain ⟨label, _, hlabel⟩ := Finset.mem_image.mp hc
    obtain ⟨label', heq⟩ := exists_allPhaseIncomingRunLabel_transport F he.symm R margin hmesh hL hy hx label
    exact Finset.mem_image.mpr ⟨label', by simp, heq.trans hlabel⟩
  · intro hc
    obtain ⟨label, _, hlabel⟩ := Finset.mem_image.mp hc
    obtain ⟨label', heq⟩ := exists_allPhaseIncomingRunLabel_transport F he R margin hmesh hL hx hy label
    exact Finset.mem_image.mpr ⟨label', by simp, heq.trans hlabel⟩



theorem normalizedCoarseChartCode_canonical_transport {d nearFactor gap L : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q) :
    (F.boxAt y q).lower = q ↔ (F.boxAt x p).lower = p := by
  have hb := normalizedCoarseChartCode_site_transport F he (CoordinateDistLE.refl L p)
  simp only [sub_add_cancel] at hb
  rw [hb]
  change q-p+(F.boxAt x p).lower = q ↔ (F.boxAt x p).lower = p
  constructor <;> intro h <;> funext i
  · have hi := congrFun h i
    simp only [Pi.add_apply, Pi.sub_apply] at hi
    omega
  · simp only [Pi.add_apply, Pi.sub_apply, h]
    omega

theorem actualRunCandidateCodes_congr_of_normalized_code {d nearFactor gap L reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (R : Box d) (margin : ℕ) (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hL : reach + 12*F.scale ≤ L)
    (hx : ∀ phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hy : ∀ phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt y) R phase reach margin)) :
    actualRunCandidateCodes F R reach margin y q = actualRunCandidateCodes F R reach margin x p := by
  unfold actualRunCandidateCodes
  simp only [normalizedCoarseChartCode_canonical_transport F he,
    allPhaseRunCodes_congr_of_normalized_code F he R margin hmesh hL hx hy]

theorem actualRunCandidateCodes_isLocallyConstant {d nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : Box d) (margin : ℕ)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin)) (p : Site d) :
    IsLocallyConstant (fun x => actualRunCandidateCodes F R reach margin x p) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  filter_upwards [(normalizedCoarseChartCode_isLocallyConstant F (reach+12*F.scale) p).eventually_eq x] with y hy
  exact actualRunCandidateCodes_congr_of_normalized_code F hy.symm R margin hmesh le_rfl (hexcl x) (hexcl y)

theorem actualRunCandidateCodes_translate {d nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : Box d) (margin : ℕ)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (g p : Site d) (x : FreeBinaryShift d) :
    actualRunCandidateCodes F R reach margin (shiftFree g x) (g+p) = actualRunCandidateCodes F R reach margin x p := by
  exact actualRunCandidateCodes_congr_of_normalized_code F
    (normalizedCoarseChartCode_translate F (reach+12*F.scale) g x p).symm R margin hmesh le_rfl
    (hexcl x) (hexcl (shiftFree g x))

theorem actualRunCandidateCodes_canonical {d nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : Box d) (margin : ℕ) (x : FreeBinaryShift d) (p : Site d)
    (hne : (actualRunCandidateCodes F R reach margin x p).Nonempty) : (F.boxAt x p).lower = p := by
  by_contra h
  simp only [actualRunCandidateCodes, if_neg h, Finset.not_nonempty_empty] at hne

theorem actualRunCandidateCodes_card_le {d nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : Box d) (margin A : ℕ)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A*F.scale) (x : FreeBinaryShift d) (p : Site d) :
    (actualRunCandidateCodes F R reach margin x p).card ≤ volume R * incomingRunTransferLoadBound d A := by
  unfold actualRunCandidateCodes
  split_ifs
  · exact selectedAllPhaseRunCodes_card_le F x R reach margin A p (fun _ => True) hmesh hreach
  · simp







theorem exists_actualRunCandidateCatalogue {d nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (R : Box d) (margin : ℕ)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin)) :
    ∃ catalogue : Finset ℕ, ∀ x p, actualRunCandidateCodes F R reach margin x p ⊆ catalogue := by
  obtain ⟨selected, hvalid, _, _, catalogue, hcatalogue⟩ := exists_coherent_relative_chart_selection F (reach+12*F.scale)
    (fun x p s => s = actualRunCandidateCodes F R reach margin x p) (fun x p => ⟨_, rfl⟩) (by
      intro x p y q he s
      change s = actualRunCandidateCodes F R reach margin x p ↔ s = actualRunCandidateCodes F R reach margin y q
      rw [actualRunCandidateCodes_congr_of_normalized_code F he R margin hmesh le_rfl (hexcl x) (hexcl y)])
  refine ⟨catalogue.biUnion id, ?_⟩
  intro x p code hcode
  apply Finset.mem_biUnion.mpr
  refine ⟨selected x p, hcatalogue x p, ?_⟩
  simpa only [id_eq, hvalid x p] using hcode



end ContinuousRectangleTilings

end

/-!
# Literal charge and routing metadata under physical transport

Physical charges transform by translation monomials. Normalizing at the
real source anchor makes the complete actual owner-fragment vector
invariant, including its literal support.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical















theorem actualCarrierVector_transport {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x y : FreeBinaryShift d) (P : Finset (Box d)) (g : Site d)
    (U : Finset (Site d)) (D : HalfOpenLatticeBox d)
    (hboxes : ∀ u ∈ U, F.boxAt y (g+u) = (F.boxAt x u).translate g) :
    actualCarrierVector F y P (U.image (fun u => g+u)) (D.translate g) =
      chargeShift P g (actualCarrierVector F x P U D) := by
  unfold actualCarrierVector
  rw [actualCarrierFragment_transport F x y g U D hboxes, finiteRegionCharge_translate_image]
  rfl





theorem normalizedActualCarrierVector_transport {d nearFactor gap L : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (P : Finset (Box d)) (U : Finset (Site d)) (D : HalfOpenLatticeBox d)
    (hU : ∀ u ∈ U, CoordinateDistLE L u p) :
    normalizedActualCarrierVector F y P q (U.image (fun u => q-p+u)) (D.translate (q-p)) =
      normalizedActualCarrierVector F x P p U D := by
  unfold normalizedActualCarrierVector
  rw [actualCarrierVector_transport F x y P (q-p) U D
    (fun u hu => normalizedCoarseChartCode_site_transport F he (hU u hu)), chargeShift_add,
    show -q+(q-p) = -p by abel]











































end ContinuousRectangleTilings

end

/-!
# Finite-key selection of normalized positive packet metadata

An auxiliary finite key can include a request color. It is not assumed to
be determined by the coarse chart. Relative positive carriers can be
normalized from actual ones and selected coherently by the joint key.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem exists_coherent_finite_key_selection {d : ℕ} {Key Y : Type*} [Finite Key]
    (key : FreeBinaryShift d → Site d → Key)
    (hlocal : ∀ p, IsLocallyConstant (fun x => key x p))
    (hshift : ∀ g x p, key (shiftFree g x) (g+p) = key x p)
    (Valid : FreeBinaryShift d → Site d → Y → Prop) (hexists : ∀ x p, ∃ y, Valid x p y)
    (hcongr : ∀ x p x' p', key x p = key x' p' → ∀ y, Valid x p y ↔ Valid x' p' y) :
    ∃ selected : FreeBinaryShift d → Site d → Y,
      (∀ x p, Valid x p (selected x p)) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g+p) = selected x p) ∧
      ∃ catalogue : Finset Y, ∀ x p, selected x p ∈ catalogue := by
  let realized := {c : Key // ∃ x p, key x p = c}
  have hvalid (c : realized) : ∃ y, ∀ x p, key x p = c.val → Valid x p y := by
    obtain ⟨x, p, hxp⟩ := c.property
    obtain ⟨y, hy⟩ := hexists x p
    exact ⟨y, fun x' p' he => (hcongr x p x' p' (hxp.trans he.symm) y).mp hy⟩
  choose choice hchoice using hvalid
  let code (x : FreeBinaryShift d) (p : Site d) : realized := ⟨key x p, x, p, rfl⟩
  have hcode (p : Site d) : IsLocallyConstant (fun x => code x p) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [(hlocal p).eventually_eq x] with y hy
    exact Subtype.ext hy
  refine ⟨fun x p => choice (code x p), ?_, ?_, ?_, ?_⟩
  · intro x p
    exact hchoice (code x p) x p rfl
  · intro p
    exact (hcode p).comp choice
  · intro g x p
    exact congrArg choice (Subtype.ext (hshift g x p))
  · letI : Fintype realized := Fintype.ofFinite realized
    exact ⟨Finset.univ.image choice, fun x p => Finset.mem_image.mpr ⟨code x p, Finset.mem_univ _, rfl⟩⟩











end ContinuousRectangleTilings

end

/-!
# Actual interval balance and positive packets from a selected whole class

The selected shared template is identified with a real actual class.
Active directions retain normal owner invariance and the exact lifted
four-dimensional incidence balance. Moving to the normalized source
frame leaves one fixed relative packet construction problem.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical









theorem WholeClassRunTuple.actual_interval_length {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (anchor : Site 4) (i : Fin 4) (hi : data.template.tails i ≠ 0) :
    ((data.route i hi).region.translate anchor).upper i = ((data.route i hi).region.translate anchor).lower i+
      ((M*data.template.tails i : ℕ) : ℤ) := by
  have h := data.template.rod_normal_length i
  rw [← data.rod_eq i hi] at h
  change anchor i+(data.route i hi).region.upper i = anchor i+(data.route i hi).region.lower i+_
  omega

/-- The chosen route has the exact full four-dimensional incidence
balance, through the unchanged literal normal interval. -/
theorem WholeClassRunTuple.lifted_actual_run_balance
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F margin hexcl x anchor)
    (hMpos : 0 < M) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) :
    let B := (data.route i hi).region.translate anchor
    let routing := (data.route i hi).routing F x anchor (hreal.2 i hi)
    ∀ D,
      (∑ E, projectedExtrusionChargeMap P i (B.lower i) (M*data.template.tails i)
        (fun C hC => (hM C hC i).trans (dvd_mul_right M _)) (routing.weight E D))-
      (∑ E, projectedExtrusionChargeMap P i (B.lower i) (M*data.template.tails i)
        (fun C hC => (hM C hC i).trans (dvd_mul_right M _)) (routing.weight D E)) =
      actualCarrierVector F x P (runGeometryCells B) (((data.route i hi).owner D).translate anchor) := by
  apply CommonIntervalOwnerRouting.lift_balance
    ((data.route i hi).routing F x anchor (hreal.2 i hi))
    (data.normalOwnerInvariant F margin hexcl hmesh hreach x anchor hreal i hi)
    (M*data.template.tails i) (Nat.mul_pos hMpos (Nat.pos_of_ne_zero hi))
    (data.actual_interval_length anchor i hi)



end ContinuousRectangleTilings

end

/-!
# The complete actual owner vector of a coherently selected run

Normal owner invariance makes the bottom owner list complete for the
whole literal rod. The lifted route then gives an exact vector identity
at every coarse box, including boxes outside that list.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical





/-- The selected common route gives the full literal target vector for
the positive edge packets, not only its values at enumerated owners. -/
theorem WholeClassRunTuple.full_actual_edge_vector
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2*meshBound ≤ reach)
    (x : FreeBinaryShift 4) (anchor : Site 4) (hreal : data.IsRealized F margin hexcl x anchor)
    (hMpos : 0 < M) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) :
    let B := (data.route i hi).region.translate anchor
    let routing := (data.route i hi).routing F x anchor (hreal.2 i hi)
    let weight := fun D E => projectedExtrusionChargeMap P i (B.lower i) (M*data.template.tails i)
      (fun C hC => (hM C hC i).trans (dvd_mul_right M _)) (routing.weight D E)
    ∀ H : HalfOpenLatticeBox 4, actualCarrierVector F x P (runGeometryCells B) H =
      ∑ e : Fin (data.route i hi).count × Fin (data.route i hi).count,
        ((if H = (((data.route i hi).owner e.2).translate anchor) then weight e.1 e.2 else 0)-
         (if H = (((data.route i hi).owner e.1).translate anchor) then weight e.1 e.2 else 0)) := by
  let B := (data.route i hi).region.translate anchor
  let routing := (data.route i hi).routing F x anchor (hreal.2 i hi)
  let weight := fun D E => projectedExtrusionChargeMap P i (B.lower i) (M*data.template.tails i)
    (fun C hC => (hM C hC i).trans (dvd_mul_right M _)) (routing.weight D E)
  change ∀ H : HalfOpenLatticeBox 4, actualCarrierVector F x P (runGeometryCells B) H =
    ∑ e : Fin (data.route i hi).count × Fin (data.route i hi).count,
      ((if H = (((data.route i hi).owner e.2).translate anchor) then weight e.1 e.2 else 0)-
       (if H = (((data.route i hi).owner e.1).translate anchor) then weight e.1 e.2 else 0))
  have hinj : Function.Injective (fun D => ((data.route i hi).owner D).translate anchor) := by
    intro D E he
    exact (data.route i hi).owner_injective (HalfOpenLatticeBox.translate_injective anchor he)
  intro H
  by_cases hm : ∃ D, ((data.route i hi).owner D).translate anchor = H
  · obtain ⟨D, rfl⟩ := hm
    simp only [hinj.eq_iff]
    rw [sum_edge_transfer_vector weight D]
    exact (data.lifted_actual_run_balance F margin hexcl hmesh hreach x anchor hreal hMpos hM i hi D).symm
  · have hout : H ∉ actualCarrierSlots F x (runGeometryCells B) := by
      rw [data.full_actual_owner_cover F margin hexcl hmesh hreach x anchor hreal i hi]
      simpa only [Finset.mem_image, Finset.mem_univ, true_and] using hm
    rw [actualCarrierVector_eq_zero_outside F x P (runGeometryCells B) hout]
    have hne (D : Fin (data.route i hi).count) : H ≠ ((data.route i hi).owner D).translate anchor :=
      fun he => hm ⟨D, he.symm⟩
    simp only [hne, if_false, sub_self, Finset.sum_const_zero]

end ContinuousRectangleTilings

end

/-!
# Actual active requests read back from the full candidate descriptor

A numerical candidate code fixes its relative macro source, relative
phase, joint class rank, axis and both directed owner slots. It tests the
coherent whole-class selector at that source. Activity is a literal
nonzero chosen edge with the target at the oriented negative owner.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical



































theorem chosenActiveRunRequests_card_le {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ) (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreach : reach ≤ A*F.scale) (x : FreeBinaryShift 4) (anchor : Site 4) :
    (chosenActiveRunRequests (reach:=reach) F margin selected x anchor).card ≤ volume R*incomingRunTransferLoadBound 4 A :=
  (Finset.card_filter_le _ _).trans (actualRunCandidateCodes_card_le F R margin A hscale hreach x anchor)







theorem actualWholeClassSelectorFamily_spec {nearFactor gap meshBound reach M base h0 A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (P : Finset (Box 4)) (R : Box 4) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (h0pos : 0 < h0) (hMpos : 0 < M) (hminmesh : ∀ j, h0 ≤ (R j : ℕ))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hmeshBase : 2*meshBound ≤ base) (hreach : 2*meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreachScale : reach ≤ A*F.scale)
    (hP : TwoAxisCondition P) (original : ↥P)
    (hAR : ∀ j, (original.val j : ℤ) ∣ (R j : ℤ)) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) :
    let selected := actualWholeClassSelectorFamily F P R margin hexcl h0pos hMpos hminmesh hmesh hmeshBase hreach
      hscale hreachScale hP original hAR hM
    (∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p)) ∧
    (∀ phase rank p, IsLocallyConstant (fun x => selected phase rank x p)) ∧
    (∀ phase rank g x p, selected phase rank (shiftFree g x) (g+p)=selected phase rank x p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro phase rank x p
    exact (exists_actual_coherent_whole_class_selection F P R margin hexcl h0pos hMpos hminmesh hmesh hmeshBase hreach
      hscale hreachScale hP original hAR hM phase rank).choose_spec.1 x p
  · intro phase rank p
    exact (exists_actual_coherent_whole_class_selection F P R margin hexcl h0pos hMpos hminmesh hmesh hmeshBase hreach
      hscale hreachScale hP original hAR hM phase rank).choose_spec.2.1 p
  · intro phase rank g x p
    exact (exists_actual_coherent_whole_class_selection F P R margin hexcl h0pos hMpos hminmesh hmesh hmeshBase hreach
      hscale hreachScale hP original hAR hM phase rank).choose_spec.2.2.1 g x p









end ContinuousRectangleTilings

end

/-!
# Geometric separation of core packets and literal face rods

Private indices are used simultaneously in every bounded free coordinate.
This includes two rods whose face and run directions are exchanged.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem protectedLaneLower_step (center pitch clearance : ℤ) (hp : 0 ≤ pitch)
    {s t : ℕ} (hst : s < t) :
    protectedLaneLower center pitch clearance s true + pitch ≤
        protectedLaneLower center pitch clearance t true ∧
      protectedLaneLower center pitch clearance t false + pitch ≤
        protectedLaneLower center pitch clearance s false := by
  have hst' : (s : ℤ) + 1 ≤ (t : ℤ) := by omega
  have hm := mul_le_mul_of_nonneg_right hst' hp
  simp only [protectedLaneLower, if_true, Bool.false_eq_true, if_false]
  constructor <;> nlinarith

theorem InProtectedLane.separated_of_ne_slot {d : ℕ} {B C : HalfOpenLatticeBox d}
    {center : Site d} {pitch clearance : ℤ} {s t : ℕ} {positive negative : Bool} {i : Fin d}
    (hB : InProtectedLane B center pitch clearance s positive i)
    (hC : InProtectedLane C center pitch clearance t negative i)
    (hp : 0 ≤ pitch) (hc : 0 ≤ clearance) (hst : s ≠ t) : B.SeparatedOnAxis C i := by
  have hs : 0 ≤ (s : ℤ) * pitch := mul_nonneg (Nat.cast_nonneg _) hp
  have ht : 0 ≤ (t : ℤ) * pitch := mul_nonneg (Nat.cast_nonneg _) hp
  rcases hB with ⟨hBl, hBu⟩
  rcases hC with ⟨hCl, hCu⟩
  cases positive <;> cases negative
  · rcases lt_or_gt_of_ne hst with h | h
    · have hh := (protectedLaneLower_step (center i) pitch clearance hp h).2
      exact Or.inr (hCu.trans (hh.trans hBl))
    · have hh := (protectedLaneLower_step (center i) pitch clearance hp h).2
      exact Or.inl (hBu.trans (hh.trans hCl))
  · simp only [protectedLaneLower, Bool.false_eq_true, if_false, if_true] at hBl hBu hCl hCu
    exact Or.inl (by nlinarith)
  · simp only [protectedLaneLower, Bool.false_eq_true, if_false, if_true] at hBl hBu hCl hCu
    exact Or.inr (by nlinarith)
  · rcases lt_or_gt_of_ne hst with h | h
    · have hh := (protectedLaneLower_step (center i) pitch clearance hp h).1
      exact Or.inl (hBu.trans (hh.trans hCl))
    · have hh := (protectedLaneLower_step (center i) pitch clearance hp h).1
      exact Or.inr (hCu.trans (hh.trans hBl))

theorem tube_separated_from_protectedLane {d : ℕ} {B C : HalfOpenLatticeBox d}
    {center : Site d} {extent pitch clearance : ℤ} {slot : ℕ} {side : Bool} {i : Fin d}
    (hB : center i - extent ≤ B.lower i ∧ B.upper i ≤ center i + extent)
    (hC : InProtectedLane C center pitch clearance slot side i)
    (hp : 0 ≤ pitch) (hclear : extent ≤ clearance) : B.SeparatedOnAxis C i := by
  have hs : 0 ≤ (slot : ℤ) * pitch := mul_nonneg (Nat.cast_nonneg _) hp
  rcases hC with ⟨hCl, hCu⟩
  cases side
  · simp only [protectedLaneLower, Bool.false_eq_true, if_false] at hCl hCu
    exact Or.inr (by nlinarith [hB.1])
  · simp only [protectedLaneLower, if_true] at hCl hCu
    exact Or.inl (by nlinarith [hB.2])



















end ContinuousRectangleTilings

end

/-!
# Actual compact sources and jointly indexed palette requests

Every selected compact core has a real incoming class code at the owner of
its literal lower corner. Finite decorations retain compact-component,
axis, endpoint and both directed edge indices. The original-run requests
use their own disjoint decoration. The potential family is allowed to
contain inactive codes; its actual density and continuous coloring remain
uniformly bounded.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical











theorem decoratedPaletteCode_injective {components vertices : ℕ} :
    Function.Injective (fun p : ℕ × JointPaletteDecoration components vertices =>
      decoratedPaletteCode p.1 p.2) := by
  intro a b h
  exact Encodable.encode_injective h





theorem jointPaletteDecoration_card (components vertices : ℕ) :
    Fintype.card (JointPaletteDecoration components vertices) =
      components + 1 + 8 * components * vertices ^ 2 := by
  simp only [JointPaletteDecoration, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Fintype.card_prod, Fintype.card_bool]
  ring

theorem jointPalettePotentialRequests_card_le {nearFactor gap components vertices A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (reach margin : ℕ)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale)
    (x : FreeBinaryShift 4) (anchor : Site 4) :
    (jointPalettePotentialRequests F R reach margin components vertices x anchor).card ≤
      volume R * incomingRunTransferLoadBound 4 A * (components + 1 + 8 * components * vertices ^ 2) := by
  have hc := actualRunCandidateCodes_card_le F R margin A hscale hreach x anchor
  unfold jointPalettePotentialRequests
  calc
    _ ≤ ∑ code ∈ actualRunCandidateCodes F R reach margin x anchor,
      ((Finset.univ : Finset (JointPaletteDecoration components vertices)).image (decoratedPaletteCode code)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _code ∈ actualRunCandidateCodes F R reach margin x anchor,
      Fintype.card (JointPaletteDecoration components vertices) :=
        Finset.sum_le_sum (fun _ _ => Finset.card_image_le.trans (by simp))
    _ = (actualRunCandidateCodes F R reach margin x anchor).card *
      Fintype.card (JointPaletteDecoration components vertices) := by simp
    _ ≤ _ := by rw [jointPaletteDecoration_card]; exact Nat.mul_le_mul_right _ hc

theorem jointPalettePotentialRequests_canonical {nearFactor gap components vertices : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (reach margin : ℕ)
    (x : FreeBinaryShift 4) (anchor : Site 4)
    (hne : (jointPalettePotentialRequests F R reach margin components vertices x anchor).Nonempty) :
    (F.boxAt x anchor).lower = anchor := by
  obtain ⟨code, hcode⟩ := hne
  obtain ⟨old, hold, _⟩ := Finset.mem_biUnion.mp hcode
  exact actualRunCandidateCodes_canonical F R margin x anchor ⟨old, hold⟩

theorem jointPalettePotentialRequests_isLocallyConstant {nearFactor gap reach components vertices : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale) (anchor : Site 4) :
    IsLocallyConstant (fun x => jointPalettePotentialRequests F R reach margin components vertices x anchor) :=
  (actualRunCandidateCodes_isLocallyConstant F R margin hscale hexcl anchor).comp
    (fun S : Finset ℕ => S.biUnion (fun code =>
      (Finset.univ : Finset (JointPaletteDecoration components vertices)).image (decoratedPaletteCode code)))

theorem jointPalettePotentialRequests_translate {nearFactor gap reach components vertices : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (margin : ℕ)
    (hscale : ∀ i, (R i : ℕ) ≤ F.scale)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (g : Site 4) (x : FreeBinaryShift 4) (anchor : Site 4) :
    jointPalettePotentialRequests F R reach margin components vertices (shiftFree g x) (g + anchor) =
      jointPalettePotentialRequests F R reach margin components vertices x anchor := by
  unfold jointPalettePotentialRequests
  rw [actualRunCandidateCodes_translate F R margin hscale hexcl]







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

theorem HalfOpenLatticeBox.separatedOnAxis_of_two_tubes {d : ℕ}
    {B C : HalfOpenLatticeBox d} (i : Fin d) (a b e₁ e₂ : ℤ)
    (hB : a - e₁ ≤ B.lower i ∧ B.upper i ≤ a + e₁)
    (hC : b - e₂ ≤ C.lower i ∧ C.upper i ≤ b + e₂)
    (hsep : e₁ + e₂ ≤ |a - b|) : B.SeparatedOnAxis C i := by
  by_cases hab : a ≤ b
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hsep
    exact Or.inl (by omega)
  · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hab))] at hsep
    exact Or.inr (by omega)

theorem global_cut_lane_separated {d : ℕ} {B C : HalfOpenLatticeBox d} {a b : Site d}
    {extent slots pitch clearance gap s : ℕ} {side : Bool} {i : Fin d}
    (hB : a i - (extent : ℤ) ≤ B.lower i ∧ B.upper i ≤ a i + (extent : ℤ))
    (hC : InProtectedLane C b (pitch : ℤ) (clearance : ℤ) s side i)
    (hs : s < slots) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hsep : a i ≠ b i → (gap : ℤ) < |a i - b i|) : B.SeparatedOnAxis C i := by
  by_cases he : a i = b i
  · have hC' : InProtectedLane C a (pitch : ℤ) (clearance : ℤ) s side i := by
      simpa only [InProtectedLane, he] using hC
    exact tube_separated_from_protectedLane hB hC' (Nat.cast_nonneg _) (by exact_mod_cast hclear)
  · apply HalfOpenLatticeBox.separatedOnAxis_of_two_tubes i (a i) (b i)
      (extent : ℤ) (paletteTubeRadius slots pitch clearance : ℤ) hB (hC.bounded_tube hs)
    have hb : (extent : ℤ) + 2 * (paletteTubeRadius slots pitch clearance : ℤ) ≤ gap := by
      exact_mod_cast hbudget
    have hr : (0 : ℤ) ≤ paletteTubeRadius slots pitch clearance := Nat.cast_nonneg _
    have h := hsep he
    omega

theorem global_lane_lane_separated {d : ℕ} {B C : HalfOpenLatticeBox d} {a b : Site d}
    {extent slots pitch clearance gap s t : ℕ} {side₁ side₂ : Bool} {i : Fin d}
    (hB : InProtectedLane B a (pitch : ℤ) (clearance : ℤ) s side₁ i)
    (hC : InProtectedLane C b (pitch : ℤ) (clearance : ℤ) t side₂ i)
    (hs : s < slots) (ht : t < slots) (hst : s ≠ t)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hsep : a i ≠ b i → (gap : ℤ) < |a i - b i|) : B.SeparatedOnAxis C i := by
  by_cases he : a i = b i
  · have hC' : InProtectedLane C a (pitch : ℤ) (clearance : ℤ) t side₂ i := by
      simpa only [InProtectedLane, he] using hC
    exact hB.separated_of_ne_slot hC' (Nat.cast_nonneg _) (Nat.cast_nonneg _) hst
  · apply HalfOpenLatticeBox.separatedOnAxis_of_two_tubes i (a i) (b i)
      (paletteTubeRadius slots pitch clearance : ℤ) (paletteTubeRadius slots pitch clearance : ℤ)
      (hB.bounded_tube hs) (hC.bounded_tube ht)
    have hb : (extent : ℤ) + 2 * (paletteTubeRadius slots pitch clearance : ℤ) ≤ gap := by
      exact_mod_cast hbudget
    have he0 : (0 : ℤ) ≤ extent := Nat.cast_nonneg _
    have h := hsep he
    omega

theorem coreRodPalette_disjoint_of_level_separation
    {B C : HalfOpenLatticeBox 4} {a b : Site 4}
    {extent slots pitch clearance gap s t : ℕ} {kind₁ kind₂ : CoreRodPaletteKind}
    (hB : CoreRodPalette B a (extent : ℤ) (pitch : ℤ) (clearance : ℤ) s kind₁)
    (hC : CoreRodPalette C b (extent : ℤ) (pitch : ℤ) (clearance : ℤ) t kind₂)
    (hvalid : kind₂.IsProper) (hs : s < slots) (ht : t < slots) (hst : s ≠ t)
    (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hsep : ∀ i, a i ≠ b i → (gap : ℤ) < |a i - b i|) : Disjoint B.cells C.cells := by
  cases kind₁ with
  | core cuts₁ =>
    cases kind₂ with
    | core cuts₂ =>
      apply core_core_disjoint cuts₁ cuts₂ hvalid
      · intro i hi hj
        exact global_cut_lane_separated (hB.cut_tube i hi) (hC.free_lane i hj) ht hclear hbudget (hsep i)
      · intro i hi hj
        exact global_lane_lane_separated (hB.free_lane i hi) (hC.free_lane i hj) hs ht hst hbudget (hsep i)
    | rod face run =>
      apply core_rod_disjoint cuts₁ face run
      · intro i hi hf hr
        exact global_cut_lane_separated (hB.cut_tube i hi) (hC.free_lane i hf hr) ht hclear hbudget (hsep i)
      · intro i hi hf hr
        exact global_lane_lane_separated (hB.free_lane i hi) (hC.free_lane i hf hr) hs ht hst hbudget (hsep i)
  | rod face₁ run₁ =>
    cases kind₂ with
    | core cuts₂ =>
      apply Disjoint.symm
      apply core_rod_disjoint cuts₂ face₁ run₁
      · intro i hi hf hr
        apply global_cut_lane_separated (hC.cut_tube i hi) (hB.free_lane i hf hr) hs hclear hbudget
        intro hne
        simpa only [abs_sub_comm] using hsep i hne.symm
      · intro i hi hf hr
        apply global_lane_lane_separated (hC.free_lane i hi) (hB.free_lane i hf hr) ht hs hst.symm hbudget
        intro hne
        simpa only [abs_sub_comm] using hsep i hne.symm
    | rod face₂ run₂ =>
      apply rod_rod_disjoint face₁ run₁ face₂ run₂
      · intro hf hr
        exact global_cut_lane_separated hB.face_tube (hC.free_lane face₁ hf hr) ht hclear hbudget (hsep face₁)
      · intro i hf hr hf' hr'
        exact global_lane_lane_separated (hB.free_lane i hf hr) (hC.free_lane i hf' hr') hs ht hst hbudget (hsep i)

theorem actualEndpointLevels_pair_separated {d nearFactor gap A C : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (p q : Site d)
    (hpq : CoordinateDistLE (C * F.scale) q p) (hfactor : 2 * A + C ≤ nearFactor)
    (i : Fin d) {a b : ℤ} (ha : a ∈ actualEndpointLevels F x A p i)
    (hb : b ∈ actualEndpointLevels F x A q i) (hne : a ≠ b) : (gap : ℤ) < |a - b| := by
  obtain ⟨B, hB, ha⟩ := (mem_actualEndpointLevels F x A p i a).mp ha
  obtain ⟨D, hD, hb⟩ := (mem_actualEndpointLevels F x A q i b).mp hb
  obtain ⟨u, hu, hup⟩ := nearbyAssignedBoxes_site_witness F x A p hB
  obtain ⟨v, hv, hvq⟩ := nearbyAssignedBoxes_site_witness F x A q hD
  have hclose : CoordinateDistLE (nearFactor * F.scale) v u :=
    (hvq.triangle (hpq.triangle hup.symm)).mono (by nlinarith)
  rw [← hu] at ha
  rw [← hv] at hb
  exact F.boxAt_levels_separated x hclose ha hb hne

/-- Local private-index coloring and the actual endpoint predicate imply
global geometric disjointness, with no common-center hypothesis. -/
theorem actual_coreRodPalette_disjoint
    {nearFactor gap A R extent slots pitch clearance s t : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {B C : HalfOpenLatticeBox 4} {a b p q : Site 4} {kind₁ kind₂ : CoreRodPaletteKind}
    (hB : CoreRodPalette B a (extent : ℤ) (pitch : ℤ) (clearance : ℤ) s kind₁)
    (hC : CoreRodPalette C b (extent : ℤ) (pitch : ℤ) (clearance : ℤ) t kind₂)
    (hvalid : kind₂.IsProper) (hs : s < slots) (ht : t < slots)
    (hlevelsB : ∀ i, a i ∈ actualEndpointLevels F x A p i)
    (hlevelsC : ∀ i, b i ∈ actualEndpointLevels F x A q i)
    (hnearB : ∀ z ∈ B.cells, CoordinateDistLE (R * F.scale) z p)
    (hnearC : ∀ z ∈ C.cells, CoordinateDistLE (R * F.scale) z q)
    (hindices : CoordinateDistLE ((2 * R) * F.scale) q p → s ≠ t)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap) :
    Disjoint B.cells C.cells := by
  apply Set.disjoint_left.mpr
  intro z hzB hzC
  have hpq : CoordinateDistLE ((2 * R) * F.scale) q p :=
    ((hnearC z hzC).symm.triangle (hnearB z hzB)).mono (by nlinarith)
  have hsep (i : Fin 4) (hne : a i ≠ b i) : (gap : ℤ) < |a i - b i| :=
    actualEndpointLevels_pair_separated F x p q hpq hfactor i (hlevelsB i) (hlevelsC i) hne
  exact Set.disjoint_left.mp (coreRodPalette_disjoint_of_level_separation hB hC hvalid hs ht
    (hindices hpq) hclear hbudget hsep) hzB hzC

end ContinuousRectangleTilings

end

/-!
# Actual global positive palette unions

Physical packet data carry literal endpoint witnesses and an actual support
bound. Regulated level separation and local private indices then derive
global disjointness and the exact entire owner vector of every finite union.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical





theorem ActualProtectedPositivePacket.disjoint_region {nearFactor gap A R extent slots pitch clearance s t : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {p q : Site 4} {kind₁ kind₂ : CoreRodPaletteKind}
    (S : ActualProtectedPositivePacket F x P A R extent pitch clearance p s kind₁)
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance q t kind₂)
    (hvalid : kind₂.IsProper) (hs : s < slots) (ht : t < slots)
    (hindices : CoordinateDistLE ((2 * R) * F.scale) q p → s ≠ t)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap) :
    Disjoint S.region T.region := by
  apply Finset.disjoint_left.mpr
  intro z hzS hzT
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hzS
  obtain ⟨l, _, hl⟩ := Finset.mem_biUnion.mp hzT
  exact Set.disjoint_left.mp (actual_coreRodPalette_disjoint F x (S.packet.palette k) (T.packet.palette l)
    hvalid hs ht S.levels T.levels (S.near k) (T.near l) hindices hfactor hclear hbudget)
    (((S.packet.box k).mem_finsetCells_iff z).mp hk) (((T.packet.box l).mem_finsetCells_iff z).mp hl)











end ContinuousRectangleTilings

end

/-!
# Canonical source bounds for compact components and their correction packets

The finite compact work-box bound is selected before the regulated scale.
Its components stay within two scales of the original core corner and five
scales of the genuine owner anchor used by the incoming request code.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem compactPacketComponent_lower_near_core {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (C B : HalfOpenLatticeBox 4)
    (width : ℕ) (collar : ℤ) (_hc : 0 ≤ collar)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar)) :
    CoordinateDistLE (2 * F.scale) B.lower C.lower := by
  have hg : gap ≤ 2 * F.scale := by have h := F.gap_lt_width; omega
  have hg' : (gap : ℤ) ≤ 2 * (F.scale : ℤ) := by exact_mod_cast hg
  intro i
  have hlo := (hn i).1
  have hhi := (hn i).2
  have hw := hwidth i
  have hw0 : (0 : ℤ) ≤ width := Nat.cast_nonneg _
  change C.lower i - collar ≤ B.lower i at hlo
  change B.lower i ≤ B.upper i ∧ B.upper i ≤ C.upper i + collar at hhi
  rw [abs_le]
  change -(2 * (F.scale : ℤ)) ≤ B.lower i - C.lower i ∧ B.lower i - C.lower i ≤ 2 * (F.scale : ℤ)
  constructor <;> omega

theorem actual_owner_lower_near_reference {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (reference : Site d) :
    CoordinateDistLE (3 * F.scale) reference (F.boxAt x reference).lower := by
  have hp : (F.boxAt x reference).lower ∈ (F.boxAt x reference).cells := by
    intro i
    have h := (F.boxAt_width x reference i).1
    have hg : (0 : ℤ) ≤ gap := Nat.cast_nonneg _
    exact ⟨le_rfl, by omega⟩
  exact (actual_coarse_site_near_reference F x reference hp).symm

theorem compactPacketComponent_lower_near_request_anchor {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C B : HalfOpenLatticeBox 4) (width : ℕ) (collar : ℤ) (hc : 0 ≤ collar)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar)) :
    CoordinateDistLE (5 * F.scale) B.lower (F.boxAt x C.lower).lower :=
  ((compactPacketComponent_lower_near_core F C B width collar hc hwidth hbudget hn).triangle
    (actual_owner_lower_near_reference F x C.lower)).mono (by omega)













end ContinuousRectangleTilings

end

/-!
# Coherent selection of positive palette certificates

Matching finite actual charts preserve both normalized endpoint incidence
and the entire normalized owner vector of every bounded relative region.
Thus pointwise physical positive certificates can be selected continuously
and equivariantly, without an assumed validity-congruence premise.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical















theorem RelativePositiveRegion.normalizedVector_congr {nearFactor gap window L : ℕ}
    {P : Finset (Box 4)} (U : RelativePositiveRegion P window)
    (F : RegulatedFaceFamily 4 nearFactor gap) {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (hwindow : window ≤ L) (D : HalfOpenLatticeBox 4) :
    U.normalizedVector F x p D = U.normalizedVector F y q D := by
  have hU : ∀ z ∈ U.atAnchor p, CoordinateDistLE L z p := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    intro i
    have hb := (mem_latticeCube w).mp (U.bound w hw) i
    have hl : (window : ℤ) ≤ L := by exact_mod_cast hwindow
    simpa only [Pi.add_apply, add_sub_cancel_left] using hb.trans hl
  have h := normalizedActualCarrierVector_transport F he P (U.atAnchor p) (D.translate p) hU
  have hregion : (U.atAnchor p).image (fun z => q - p + z) = U.atAnchor q := by
    unfold RelativePositiveRegion.atAnchor
    rw [siteImage_translate_add, sub_add_cancel]
  have howner : (D.translate p).translate (q - p) = D.translate q := by
    rw [HalfOpenLatticeBox.translate_add, sub_add_cancel]
  rw [hregion, howner] at h
  exact h.symm

theorem actual_normalized_endpoint_membership_congr {d nearFactor gap A L : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (hL : A * F.scale ≤ L) (center : Site d) (i : Fin d) :
    p i + center i ∈ actualEndpointLevels F x A p i ↔
      q i + center i ∈ actualEndpointLevels F y A q i := by
  have transport {x y : FreeBinaryShift d} {p q : Site d}
      (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
      (h : p i + center i ∈ actualEndpointLevels F x A p i) :
      q i + center i ∈ actualEndpointLevels F y A q i := by
    obtain ⟨B, hB, hlevel⟩ := (mem_actualEndpointLevels F x A p i _).mp h
    have hb := nearbyAssignedBoxes_transport F he hL
    have hBm : B.translate (q - p) ∈ nearbyAssignedBoxes F y A q := by
      rw [hb]
      exact Finset.mem_image.mpr ⟨B, hB, rfl⟩
    apply (mem_actualEndpointLevels F y A q i _).mpr
    refine ⟨_, hBm, ?_⟩
    rcases hlevel with hlevel | hlevel
    · left
      change q i + center i = (q - p) i + B.lower i
      simp only [Pi.sub_apply]
      omega
    · right
      change q i + center i = (q - p) i + B.upper i
      simp only [Pi.sub_apply]
      omega
  exact ⟨transport he, transport he.symm⟩



end ContinuousRectangleTilings

end

/-!
# Genuine compact endpoint padding from merging and incidence refinement

Unmarked grid boundary faces avoid every coarse endpoint whose witness is
in the marking neighborhood. In a variable aligned direction the incidence
profile excludes every chart endpoint from the entire assembled interval.
The bounded core therefore inherits padding at both old endpoints.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

/-- Projection of an actual coarse site onto one of its own faces supplies
a physical marking witness, even when the two boxes do not intersect. -/
theorem actual_unmarked_grid_plane_far {d nearFactor gap A C reach margin meshBound : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (u anchor : Site d) (i : Fin d)
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound)
    (hanchor : CoordinateDistLE (C * F.scale) (periodicGridAnchor R phase u) anchor)
    (hreach : (A + C) * F.scale ≤ reach) (hnormal : margin + meshBound + 1 ≤ reach)
    (hunmarked : ¬ MacroGridFaceMarked (F.boxAt x) R phase reach margin u i)
    {level : ℤ} (hlevel : level ∈ actualEndpointLevels F x A anchor i) :
    (margin : ℤ) < |level - (offsetVector phase i + (u i + 1) * (R i : ℤ))| := by
  by_contra hclose
  have hc : |level - (offsetVector phase i + (u i + 1) * (R i : ℤ))| ≤ (margin : ℤ) := by omega
  obtain ⟨B, hB, he⟩ := (mem_actualEndpointLevels F x A anchor i level).mp hlevel
  obtain ⟨s, hs, hsa⟩ := nearbyAssignedBoxes_site_witness F x A anchor hB
  have hsnear : CoordinateDistLE reach s (periodicGridAnchor R phase u) :=
    (hsa.triangle hanchor.symm).mono (by nlinarith)
  have hBoxPos := (F.boxAt_width x s i).1
  have hGap0 : (0 : ℤ) ≤ gap := Nat.cast_nonneg _
  have make (upper : Bool) (hl : coarseFaceLevel (F.boxAt x) s i upper = level) :
      MacroGridFaceMarked (F.boxAt x) R phase reach margin u i := by
    let q : ℤ := if upper then (F.boxAt x s).upper i - 1 else (F.boxAt x s).lower i
    let w : Site d := Function.update s i q
    have hwBox : w ∈ (F.boxAt x s).cells := by
      intro j
      by_cases hj : j = i
      · subst j
        cases upper <;> simp only [w, q, Function.update_self, Bool.false_eq_true, if_false, if_true] <;>
          constructor <;> omega
      · simpa only [w, Function.update_of_ne hj] using F.boxAt_contains x s j
    have hwAssign : F.boxAt x w = F.boxAt x s := F.boxAt_agrees_on_box x hwBox
    have hwAdj : CoarseFaceAdjacent (F.boxAt x) w i upper := by
      refine ⟨by simpa only [hwAssign] using hwBox, ?_⟩
      rw [hwAssign]
      cases upper <;> simp [w, q]
    have hwLevel : coarseFaceLevel (F.boxAt x) w i upper = level := by
      simpa only [coarseFaceLevel, hwAssign] using hl
    refine ⟨w, upper, hwAdj, ?_, by simpa only [hwLevel] using hc⟩
    intro j
    by_cases hj : j = i
    · subst j
      have hq : level - 1 ≤ q ∧ q ≤ level := by
        cases upper <;> simp only [coarseFaceLevel, Bool.false_eq_true, if_false, if_true] at hl <;>
          simp only [q, Bool.false_eq_true, if_false, if_true] <;> omega
      have hdist := abs_le.mp hc
      have hm : (R i : ℤ) ≤ (meshBound : ℤ) := by exact_mod_cast hmesh i
      have hn : (margin : ℤ) + (meshBound : ℤ) + 1 ≤ (reach : ℤ) := by exact_mod_cast hnormal
      simp only [w, Function.update_self]
      rw [abs_le]
      simp only [periodicGridAnchor]
      constructor <;> nlinarith
    · simpa only [w, Function.update_of_ne hj] using hsnear j
  rcases he with he | he
  · apply hunmarked
    apply make false
    simpa only [coarseFaceLevel, Bool.false_eq_true, if_false, hs] using he.symm
  · apply hunmarked
    apply make true
    simpa only [coarseFaceLevel, if_true, hs] using he.symm

/-- An incidence-refined nonsingleton interval cannot contain any endpoint
of a listed box, irrespective of its tangential position. -/
theorem AlignedAnchorClass.variable_axis_endpoint_outside {d : ℕ}
    (C : AlignedAnchorClass d) (D : HalfOpenLatticeBox d) (hrefine : C.RefinesIncidence D)
    (i : Fin d) (hcount : 1 < (C.count i : ℕ)) (upper : Bool) :
    let level := if upper then D.upper i else D.lower i
    level < C.origin i ∨ C.assembledBox.upper i ≤ level := by
  let level := if upper then D.upper i else D.lower i
  let mesh : ℤ := (C.step i : ℤ)
  let q : ℤ := (level - C.origin i) / mesh
  let last : Offset C.count := Function.update C.zeroIndex i
    ⟨(C.count i : ℕ) - 1, by have h := (C.count i).property; omega⟩
  have hrank := C.incidence_rank_eq hrefine last i
  have hq : q ∈ C.incidenceCuts D i := by
    cases upper <;> simp [q, level, mesh, AlignedAnchorClass.incidenceCuts, carrierEndpointCuts]
  have hq1 : q + 1 ∈ C.incidenceCuts D i := by
    cases upper <;> simp [q, level, mesh, AlignedAnchorClass.incidenceCuts, carrierEndpointCuts]
  have h₁ := anchorIntervalRank_compare (C.incidenceCuts D i) hrank hq
  have h₂ := anchorIntervalRank_compare (C.incidenceCuts D i) hrank hq1
  simp only [last, Function.update_self] at h₁ h₂
  have hcountZ : 1 < (C.count i : ℤ) := by exact_mod_cast hcount
  have hlast : (((C.count i : ℕ) - 1 : ℕ) : ℤ) = (C.count i : ℤ) - 1 := by
    have h := (C.count i).property
    omega
  rw [hlast] at h₁ h₂
  have hout : q < 0 ∨ (C.count i : ℤ) ≤ q := by omega
  have hm : 0 < mesh := by dsimp only [mesh]; exact_mod_cast (C.step i).property
  have hb := grid_floor_bounds (C.origin i) mesh level hm
  change C.origin i + q * mesh ≤ level ∧ level < C.origin i + (q + 1) * mesh at hb
  have hfull : C.fringe i = C.step i := by
    rcases C.stationary_or_full i with h | h
    · omega
    · exact h
  change level < C.origin i ∨ C.assembledBox.upper i ≤ level
  rcases hout with h | h
  · left
    have hqm := mul_le_mul_of_nonneg_right (show q + 1 ≤ 0 by omega) hm.le
    omega
  · right
    have hqm := mul_le_mul_of_nonneg_right h hm.le
    change C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ) ≤ level
    rw [Nat.cast_mul, hfull]
    dsimp only [mesh] at hqm
    nlinarith

/-- Long-tail endpoints are protected by the literal full assembled
interval; short sides retain its already protected outer endpoint. -/
theorem VariableRunTemplate.core_endpoint_avoidance {d M base h0 padding : ℕ}
    {C : AlignedAnchorClass d} (T : VariableRunTemplate C M base h0)
    (levels : Fin d → Finset ℤ) (hpad : padding ≤ h0)
    (hlower : ∀ i level, level ∈ levels i → (padding : ℤ) ≤ |C.origin i - level|)
    (hupper : ∀ i, T.tails i = 0 → ∀ level, level ∈ levels i →
      (padding : ℤ) ≤ |C.assembledBox.upper i - level|)
    (houtside : ∀ i, T.tails i ≠ 0 → ∀ level, level ∈ levels i →
      level ≤ C.origin i ∨ C.assembledBox.upper i ≤ level) :
    ∀ i level, level ∈ levels i →
      (padding : ℤ) ≤ |(runGeometryBox C.origin T.core).lower i - level| ∧
      (padding : ℤ) ≤ |(runGeometryBox C.origin T.core).upper i - level| := by
  intro i level hlevel
  refine ⟨hlower i level hlevel, ?_⟩
  by_cases ht : T.tails i = 0
  · have hside := T.side_eq i
    rw [ht, Nat.mul_zero, Nat.add_zero] at hside
    have he : (runGeometryBox C.origin T.core).upper i = C.assembledBox.upper i := by
      change C.origin i + (T.core i : ℤ) = C.origin i + _
      rw [← hside]
    rw [he]
    exact hupper i ht level hlevel
  · have hc : (padding : ℤ) ≤ (T.core i : ℤ) := by exact_mod_cast hpad.trans (T.bounds i).1
    have htail : padding ≤ M * T.tails i := by
      rcases (T.bounds i).2.2 with h | h
      · exact False.elim (ht h)
      · exact hpad.trans h
    have htailZ : (padding : ℤ) ≤ (M : ℤ) * (T.tails i : ℤ) := by exact_mod_cast htail
    have hside := congrArg (fun n : ℕ => (n : ℤ)) (T.side_eq i)
    simp only [Nat.cast_mul, Nat.cast_add] at hside
    have hout := houtside i ht level hlevel
    change (padding : ℤ) ≤ |C.origin i + (T.core i : ℤ) - level|
    rcases hout with h | h
    · rw [abs_of_nonneg (by omega)]
      omega
    · change C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ) ≤ level at h
      simp only [Nat.cast_mul] at h
      rw [abs_of_nonpos (by omega)]
      omega



end ContinuousRectangleTilings

end

/-!
# Actual endpoint padding of compressed aligned families

Both outer endpoints of an aligned family come from completed grid-class
boundaries. Their witnesses are controlled by the real common owner domain.
Incidence refinement then protects the internal bounded-core endpoint.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical



theorem AlignedAnchorClass.lastAxisIndex_upper {d : ℕ} (C : AlignedAnchorClass d) (i : Fin d) :
    (C.copyBox (C.lastAxisIndex i)).upper i = C.assembledBox.upper i := by
  have he := C.indexStep_eq_fringe (C.lastAxisIndex i) i
  change C.origin i + (((C.lastAxisIndex i) i).val : ℤ) * (C.step i : ℤ) + (C.fringe i : ℤ) =
    C.origin i + (((C.fringe i : ℕ) * (C.count i : ℕ) : ℕ) : ℤ)
  rw [he]
  simp only [lastAxisIndex, Function.update_self, Nat.cast_mul]
  have hn : (((C.count i : ℕ) - 1 : ℕ) : ℤ) = (C.count i : ℤ) - 1 := by
    have hp : 0 < (C.count i : ℕ) := (C.count i).property
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) (Nat.sub_add_cancel (show 1 ≤ (C.count i : ℕ) by omega))
    simp only [Nat.cast_add, Nat.cast_one] at hcast
    omega
  rw [hn]
  ring

theorem ActualAlignedFiber.grid_anchors_near_origin {d nearFactor gap reach margin : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site d)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (t : Offset T.family.count) :
    CoordinateDistLE (3 * F.scale) (periodicGridAnchor R phase (T.lower + offsetVector t)) T.family.origin := by
  have hzero := howner T.family.zeroIndex
  have horigin : periodicGridAnchor R phase (T.lower + offsetVector T.family.zeroIndex) = T.family.origin := by
    rw [T.origin_eq]
    congr 1
    funext i
    simp [offsetVector, AlignedAnchorClass.zeroIndex]
  rw [horigin] at hzero
  intro i
  have ht := howner t i
  have hz := hzero i
  have hw := (F.boxAt_width x owner i).2
  rw [abs_le]
  change -(3 * (F.scale : ℤ)) ≤ _ ∧ _ ≤ 3 * (F.scale : ℤ)
  constructor <;> omega

theorem ActualAlignedFiber.boundary_grid_anchor_near_origin {d nearFactor gap reach margin meshBound : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site d)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (t : Offset T.family.count) (i : Fin d) (upper : Bool) :
    let B := macroIndexBlockTranslate (T.lower + offsetVector t) T.shape
    let u := if upper then macroUpperBoundaryOrigin B i else macroLowerBoundaryOrigin B i
    CoordinateDistLE (4 * F.scale) (periodicGridAnchor R phase u) T.family.origin := by
  dsimp only
  let B := macroIndexBlockTranslate (T.lower + offsetVector t) T.shape
  let u := if upper then macroUpperBoundaryOrigin B i else macroLowerBoundaryOrigin B i
  have hvalid := (T.copy_class t (T.lower + offsetVector t)).mpr (MacroMergeEquivalent.refl _ _)
  have hindex : CoordinateDistLE 1 u (T.lower + offsetVector t) := by
    intro j
    have hs := T.shape_width j
    have hl : T.shape.lower j = 0 := by simpa only [Pi.zero_apply] using congrFun T.shape_lower j
    have hv := hvalid j
    simp only [macroIndexBlockTranslate, Pi.add_apply] at hv
    rw [hl] at hs hv
    by_cases hj : j = i
    · subst j
      cases upper <;>
        simp only [u, B, Bool.false_eq_true, if_false, if_true, macroUpperBoundaryOrigin,
          macroLowerBoundaryOrigin, Function.update_self, macroIndexBlockTranslate] at * <;>
        simp only [Pi.add_apply, hl, add_zero] at * <;>
        rw [abs_le] <;> constructor <;> omega
    · cases upper <;>
        simp only [u, B, Bool.false_eq_true, if_false, if_true, macroUpperBoundaryOrigin,
          macroLowerBoundaryOrigin, Function.update_of_ne hj, macroIndexBlockTranslate] <;>
        simp only [Pi.add_apply, hl, add_zero] <;>
        rw [abs_le] <;> constructor <;> omega
  have hphysical := periodicGridAnchor_distance R phase hmesh hindex
  have hnear := hphysical.triangle (T.grid_anchors_near_origin owner howner t)
  exact hnear.mono (by nlinarith)





end ContinuousRectangleTilings

end

/-!
# Endpoint padding for actual selected compact cores

The owner-domain and witness-chart hypotheses are derived from the real
joint fibre. A marking reach of seven coarse scales sees every endpoint
needed by the atomic-stratum construction. No four-plane junction is an
assumption of the padding theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem actual_local_family_owner_anchors {nearFactor gap reach margin : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (t : Offset (localCatalogueFamily F x R phase reach margin hexcl owner q).family.count) :
    periodicGridAnchor R phase ((localCatalogueFamily F x R phase reach margin hexcl owner q).lower + offsetVector t) ∈
      (F.boxAt x owner).cells := by
  have ht := (localCatalogueFamily F x R phase reach margin hexcl owner q).index_mem t
  have hI := (Finset.mem_filter.mp ht).1
  exact (mem_actualOwnerIndexDomain F x R phase owner _).mp hI









end ContinuousRectangleTilings

end

/-!
# Literal all-phase macrocurrent with signed coefficient-copy tags

An integer macro coefficient is represented by finitely many distinct
outer tags, each of sign +1 or -1. These tags remain distinct even when
their physical macrobox and their natural request descriptor coincide.
The exact merged phase intersections, with every literal cell charge,
sum to the original owner charge.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



theorem sum_integerCopySigns (z : ℤ) : (∑ _k : Fin z.natAbs, integerCopySign z) = z := by
  by_cases hz : z < 0
  · simp [integerCopySign, hz, abs_of_neg hz]
  · simp [integerCopySign, hz, abs_of_nonneg (le_of_not_gt hz)]

theorem sum_signedCoefficientCopies {A : Type*} [AddCommGroup A] (z : ℤ) (a : A) :
    (∑ _k : Fin z.natAbs, integerCopySign z • a) = z • a := by
  rw [← Finset.sum_smul, sum_integerCopySigns]













theorem sum_finite_signed_copies {ι A : Type*} [Fintype ι] [AddCommGroup A]
    (Phase : ι → Type*) [∀ i, Fintype (Phase i)] (coefficient : ι → ℤ)
    (current : ∀ i, Phase i → A) :
    (∑ tag : (Σ i : ι, Fin (coefficient i).natAbs), ∑ phase : Phase tag.1,
      integerCopySign (coefficient tag.1) • current tag.1 phase) =
      ∑ i : ι, ∑ phase : Phase i, coefficient i • current i phase := by
  simp only [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ k : Fin (coefficient i).natAbs, ∑ phase : Phase i,
    integerCopySign (coefficient i) • current i phase) = _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro phase _
  exact sum_signedCoefficientCopies (coefficient i) (current i phase)

theorem sum_macroCoefficientCopies {d : ℕ} {A : Type*} [AddCommGroup A]
    (palette : Finset (Box d)) (a b : ℕ+) (c : Box d → ℤ)
    (current : (R : Box d) → (e : MacroVariant d) → Offset (expandedBox a b R e) → A) :
    (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
      tag.sign • current tag.1.1.val tag.1.2 phase) =
      ∑ R ∈ palette, ∑ e : MacroVariant d, ∑ phase : Offset (expandedBox a b R e),
        (c R * macroVariantWeight e) • current R e phase := by
  have h := sum_finite_signed_copies
    (fun index : ↥palette × MacroVariant d => Offset (expandedBox a b index.1.val index.2))
    (fun index => c index.1.val * macroVariantWeight index.2)
    (fun index phase => current index.1.val index.2 phase)
  change (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
    tag.sign • current tag.1.1.val tag.1.2 phase) =
      ∑ index : ↥palette × MacroVariant d, ∑ phase : Offset (expandedBox a b index.1.val index.2),
        (c index.1.val * macroVariantWeight index.2) • current index.1.val index.2 phase at h
  rw [Fintype.sum_prod_type] at h
  exact h.trans (Finset.sum_coe_sort palette (fun R =>
    ∑ e : MacroVariant d, ∑ phase : Offset (expandedBox a b R e),
      (c R * macroVariantWeight e) • current R e phase))







end ContinuousRectangleTilings

end

/-!
# Exact finite current indexed by completed-carrier lower corners

Each completed class has a unique literal lower-corner index. Finite-region
currents can therefore use the same representatives as the actual owner
catalogues, with no quotient-class multiplicity and no lost phase.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical





theorem canonicalMergedLower_spec {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (u : Site d) :
    MergedLowerCorner mark (canonicalMergedLower hexcl u) ∧
      MacroMergeEquivalent mark u (canonicalMergedLower hexcl u) :=
  (exists_mergedLowerCorner hexcl u).choose_spec

theorem canonicalMergedLower_eq_iff {d : ℕ} {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (u r : Site d) (hr : MergedLowerCorner mark r) :
    canonicalMergedLower hexcl u = r ↔ MacroMergeEquivalent mark r u := by
  have h := canonicalMergedLower_spec hexcl u
  constructor
  · intro he
    exact he ▸ h.2.symm
  · intro he
    exact (hr.unique h.1 (he.trans h.2)).symm



theorem mem_regionLowerCornerRepresentatives_lower {d : ℕ} (R : Box d) (phase : Offset R)
    {mark : Site d → Fin d → Prop} (hexcl : MarkedPlaneExclusion mark) (S : Finset (Site d))
    {r : Site d} (hr : r ∈ regionLowerCornerRepresentatives R phase hexcl S) : MergedLowerCorner mark r := by
  obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hr
  exact (canonicalMergedLower_spec hexcl _).1

theorem sum_lowerCornerRepresentativePieces {d : ℕ} {A : Type*} [AddCommMonoid A]
    (R : Box d) (phase : Offset R) {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (S : Finset (Site d)) (charge : Site d → A) :
    (∑ r ∈ regionLowerCornerRepresentatives R phase hexcl S,
      ∑ z ∈ representativeCarrierPiece mark R phase S r, charge z) = ∑ z ∈ S, charge z := by
  have h := Finset.sum_fiberwise_of_maps_to
    (s := S) (t := regionLowerCornerRepresentatives R phase hexcl S)
    (fun z hz => Finset.mem_image_of_mem
      (fun z => canonicalMergedLower hexcl (periodicGridEquiv R phase z).1) hz) charge
  change (∑ r ∈ regionLowerCornerRepresentatives R phase hexcl S,
    ∑ z ∈ S.filter (fun z => canonicalMergedLower hexcl (periodicGridEquiv R phase z).1 = r), charge z) = _ at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro r hr
  have hlower := mem_regionLowerCornerRepresentatives_lower R phase hexcl S hr
  congr 1
  ext z
  simp only [representativeCarrierPiece, Finset.mem_filter,
    canonicalMergedLower_eq_iff hexcl _ r hlower]

theorem periodicGrid_index_anchor_near_site {d meshBound : ℕ} (R : Box d) (phase : Offset R)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (z : Site d) :
    CoordinateDistLE meshBound (periodicGridAnchor R phase (periodicGridEquiv R phase z).1) z := by
  have h := (periodicGridEquiv R phase).symm_apply_apply z
  rw [periodicGridEquiv_symm_apply] at h
  intro i
  have hi := congrFun h i
  have ho0 : (0 : ℤ) ≤ (((periodicGridEquiv R phase z).2 i).val : ℤ) := Nat.cast_nonneg _
  have ho : (((periodicGridEquiv R phase z).2 i).val : ℤ) < (R i : ℤ) := by
    exact_mod_cast ((periodicGridEquiv R phase z).2 i).isLt
  have hm : (R i : ℤ) ≤ (meshBound : ℤ) := by exact_mod_cast hmesh i
  simp only [Pi.add_apply, offsetVector] at hi
  rw [abs_le]
  constructor <;> omega

theorem canonicalMergedLower_anchor_near_site {d meshBound : ℕ} (R : Box d) (phase : Offset R)
    {mark : Site d → Fin d → Prop} (hexcl : MarkedPlaneExclusion mark)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (z : Site d) :
    CoordinateDistLE (2 * meshBound)
      (periodicGridAnchor R phase (canonicalMergedLower hexcl (periodicGridEquiv R phase z).1)) z := by
  have hindex := (canonicalMergedLower_spec hexcl (periodicGridEquiv R phase z).1).2.distance_one hexcl
  have hgrid := periodicGridAnchor_distance R phase hmesh hindex.symm
  have h := hgrid.triangle (periodicGrid_index_anchor_near_site R phase hmesh z)
  exact h.mono (by omega)

theorem lowerCornerRepresentative_source_in_incoming_chart {d nearFactor gap meshBound reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale) (reference : Site d)
    {r : Site d} (hr : r ∈ regionLowerCornerRepresentatives R phase hexcl (runGeometryCells (F.boxAt x reference))) :
    F.boxAt x (periodicGridAnchor R phase r) ∈ nearbyAssignedBoxes F x 5 reference := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hr
  have hnear := (canonicalMergedLower_anchor_near_site R phase hexcl hmesh z).triangle
    (actual_coarse_site_near_reference F x reference ((mem_runGeometryCells _ _).mp hz))
  exact nearbyAssignedBoxes_mem F x 5 reference _ (hnear.mono (by nlinarith))

end ContinuousRectangleTilings

end

/-!
# Exact incoming owner-catalogue current

Completed carriers are counted once at their real lower corner. Their
source owners lie in the actual five-scale incoming chart. Extending to
the complete finite owner domains adds only empty intersection pieces.
Grouping by joint fibres yields the exact full actual owner-vector sum.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem ownerRepresentative_source_assignment {d nearFactor gap reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (D : HalfOpenLatticeBox d)
    (hD : F.boxAt x D.lower = D) {u : Site d}
    (hu : u ∈ ownerRepresentatives F x R phase reach margin (actualOwnerIndexDomain F x R phase D.lower)) :
    F.boxAt x (periodicGridAnchor R phase u) = D := by
  have hI := (Finset.mem_filter.mp hu).1
  have hOwner := (mem_actualOwnerIndexDomain F x R phase D.lower u).mp hI
  exact (F.boxAt_agrees_on_box x hOwner).trans hD



theorem incomingOwnerRepresentatives_pairwiseDisjoint {d nearFactor gap reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R) (reference : Site d) :
    (nearbyAssignedBoxes F x 5 reference : Set (HalfOpenLatticeBox d)).PairwiseDisjoint
      (fun D => ownerRepresentatives F x R phase reach margin (actualOwnerIndexDomain F x R phase D.lower)) := by
  intro D hD E hE hne
  apply Finset.disjoint_left.mpr
  intro u hu hv
  have h₁ := ownerRepresentative_source_assignment F x R phase D
    (nearbyAssignedBoxes_lower_reference F x 5 reference hD) hu
  have h₂ := ownerRepresentative_source_assignment F x R phase E
    (nearbyAssignedBoxes_lower_reference F x 5 reference hE) hv
  exact hne (h₁.symm.trans h₂)

theorem regionLowerCornerRepresentatives_subset_incoming
    {d nearFactor gap meshBound reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale) (reference : Site d) :
    regionLowerCornerRepresentatives R phase hexcl (runGeometryCells (F.boxAt x reference)) ⊆
      incomingOwnerRepresentatives (reach := reach) (margin := margin) F x R phase reference := by
  intro r hr
  let D := F.boxAt x (periodicGridAnchor R phase r)
  have hD := lowerCornerRepresentative_source_in_incoming_chart F x R phase hexcl hmesh hscale reference hr
  have href := nearbyAssignedBoxes_lower_reference F x 5 reference hD
  apply Finset.mem_biUnion.mpr
  refine ⟨D, hD, Finset.mem_filter.mpr ⟨?_, mem_regionLowerCornerRepresentatives_lower R phase hexcl _ hr⟩⟩
  apply (mem_actualOwnerIndexDomain F x R phase D.lower r).mpr
  rw [href]
  exact F.boxAt_contains x (periodicGridAnchor R phase r)

theorem representativeCarrierPiece_empty_outside_regionRepresentatives
    {d : ℕ} (R : Box d) (phase : Offset R) {mark : Site d → Fin d → Prop}
    (hexcl : MarkedPlaneExclusion mark) (S : Finset (Site d)) (u : Site d)
    (hu : MergedLowerCorner mark u) (hout : u ∉ regionLowerCornerRepresentatives R phase hexcl S) :
    representativeCarrierPiece mark R phase S u = ∅ := by
  ext z
  simp only [representativeCarrierPiece, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro hz hrel
  apply hout
  exact Finset.mem_image.mpr ⟨z, hz, (canonicalMergedLower_eq_iff hexcl _ u hu).mpr hrel⟩

theorem incoming_ownerRepresentative_current {d nearFactor gap meshBound reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (P : Finset (Box d)) (reference : Site d) :
    (∑ D ∈ nearbyAssignedBoxes F x 5 reference,
      ∑ u ∈ ownerRepresentatives F x R phase reach margin (actualOwnerIndexDomain F x R phase D.lower),
        finiteRegionCharge P (representativeCarrierPiece
          (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase
          (runGeometryCells (F.boxAt x reference)) u)) =
            finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  rw [← Finset.sum_biUnion (incomingOwnerRepresentatives_pairwiseDisjoint F x R phase reference)]
  let S := runGeometryCells (F.boxAt x reference)
  have hsub := regionLowerCornerRepresentatives_subset_incoming F x R phase hexcl hmesh hscale reference
  trans ∑ u ∈ regionLowerCornerRepresentatives R phase hexcl S,
    finiteRegionCharge P (representativeCarrierPiece
      (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S u)
  · symm
    apply Finset.sum_subset hsub
    intro u hu hout
    obtain ⟨D, _, huD⟩ := Finset.mem_biUnion.mp hu
    have he := representativeCarrierPiece_empty_outside_regionRepresentatives R phase hexcl S u
      (Finset.mem_filter.mp huD).2 hout
    rw [he]
    simp [finiteRegionCharge]
  · exact sum_lowerCornerRepresentativePieces R phase hexcl S _

/-- Each phase's full literal current equals the sum over the actual
finite incoming joint catalogues, before choosing any positive packets. -/
theorem incoming_actual_family_current {d nearFactor gap meshBound reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (R : Box d) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (P : Finset (Box d)) (reference : Site d) :
    (∑ D ∈ nearbyAssignedBoxes F x 5 reference,
      ∑ q : LocalClassIndex F x R phase reach margin D.lower,
        actualCarrierVector F x P
          (runGeometryCells (localCatalogueFamily F x R phase reach margin hexcl D.lower q).family.assembledBox)
          (F.boxAt x reference)) = finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  have hcharge (C : HalfOpenLatticeBox d) :
      actualCarrierVector F x P (runGeometryCells C) (F.boxAt x reference) =
        finiteRegionCharge P (runGeometryCells (F.boxAt x reference) ∩ runGeometryCells C) := by
    unfold actualCarrierVector
    rw [actualCarrierFragment_eq_inter F x _ ⟨reference, rfl⟩, Finset.inter_comm]
  trans ∑ D ∈ nearbyAssignedBoxes F x 5 reference,
    ∑ u ∈ ownerRepresentatives F x R phase reach margin (actualOwnerIndexDomain F x R phase D.lower),
      finiteRegionCharge P (representativeCarrierPiece
        (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase
        (runGeometryCells (F.boxAt x reference)) u)
  · apply Finset.sum_congr rfl
    intro D _
    have hagg := owner_joint_current_aggregate F x R phase reach margin
      (actualOwnerIndexDomain F x R phase D.lower) (localWitnessBoxes F x R phase reach D.lower)
      hexcl P (runGeometryCells (F.boxAt x reference))
    rw [hagg]
    apply Finset.sum_congr rfl
    intro q _
    have h := congrFun
      ((localCatalogueFamily F x R phase reach margin hexcl D.lower q).family.actualCarrierVector_eq_sum F x P)
      (F.boxAt x reference)
    simpa only [hcharge] using h
  · exact incoming_ownerRepresentative_current F x R phase hexcl hmesh hscale P reference

end ContinuousRectangleTilings

end

/-!
# Complete signed all-phase current through actual compact/run catalogues

Every coefficient copy, phase, real incoming source owner and real joint
class remains in the sum. The same identity holds after each actual class
is replaced by its literal bounded core and four literal one-axis rods.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem sum_signed_macro_phase_copies_constant {d : ℕ} {A : Type*} [AddCommGroup A]
    (palette : Finset (Box d)) (a b : ℕ+) (c : Box d → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant d,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1) (value : A) :
    (∑ tag : MacroCoefficientCopy palette c, ∑ _phase : Offset (tag.box a b), tag.sign • value) = value := by
  rw [sum_macroCoefficientCopies palette a b c (fun _ _ _ => value)]
  simp only [← Finset.sum_smul]
  rw [sum_all_phase_macro_weights palette a b c hweights, one_smul]

theorem signed_tagged_actual_family_current
    {d nearFactor gap meshBound reach margin : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (palette P : Finset (Box d)) (a b : ℕ+) (c : Box d → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant d,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (hmesh : ∀ tag : MacroCoefficientCopy palette c, ∀ i, (tag.box a b i : ℕ) ≤ meshBound)
    (hscale : meshBound ≤ F.scale)
    (hexcl : ∀ (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)),
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin))
    (reference : Site d) :
    (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
      ∑ D ∈ nearbyAssignedBoxes F x 5 reference,
        ∑ q : LocalClassIndex F x (tag.box a b) phase reach margin D.lower,
          tag.sign • actualCarrierVector F x P
            (runGeometryCells (localCatalogueFamily F x (tag.box a b) phase reach margin
              (hexcl tag phase) D.lower q).family.assembledBox) (F.boxAt x reference)) =
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  have hphase (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)) :
      (∑ D ∈ nearbyAssignedBoxes F x 5 reference,
        ∑ q : LocalClassIndex F x (tag.box a b) phase reach margin D.lower,
          tag.sign • actualCarrierVector F x P
            (runGeometryCells (localCatalogueFamily F x (tag.box a b) phase reach margin
              (hexcl tag phase) D.lower q).family.assembledBox) (F.boxAt x reference)) =
        tag.sign • finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
    have h := incoming_actual_family_current F x (tag.box a b) phase (hexcl tag phase)
      (hmesh tag) hscale P reference
    simpa only [Finset.smul_sum] using congrArg (fun value => tag.sign • value) h
  simp_rw [hphase]
  exact sum_signed_macro_phase_copies_constant palette a b c hweights _



end ContinuousRectangleTilings

end

/-!
# Exact directional four-dimensional filler and global assembly interface

This is the restricted statement in the archived directional-filler note.
The designated run class is retained even when its normal interval is
bounded. The local minimum precedes hole count and bounded side catalogue;
separation and ambient threshold may depend on those finite bounds.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical















theorem DirectionalResidualCertificate.fill {P : Finset (Box 4)} {M g0 K B0 G L : ℕ}
    {movie : Fin 4} {ambient : HalfOpenLatticeBox 4} {residual : Finset (Site 4)}
    (certificate : DirectionalResidualCertificate P M movie g0 K B0 G ambient residual)
    (filler : DirectionalFillerAt P M movie g0 K B0 G L)
    (hlarge : ∀ i, (L : ℤ) ≤ ambient.upper i - ambient.lower i) :
    FiniteRegionTiling P residual := by
  have hz := certificate.charge_zero
  rw [certificate.literal_residual] at hz ⊢
  exact filler ambient certificate.holes certificate.box certificate.kind hlarge
    certificate.admissible certificate.separated hz

/-- Once the actual positive overlay supplies these literal directional
residual certificates, the sole remaining local hypothesis is exactly the
archived directional filler. Continuity follows from the prescribed field;
individual local filling choices need not be assumed continuous. -/
theorem RegulatedFaceFamily.hasContinuousTiling_of_directionalResidualCertificates
    {nearFactor gap M g0 K B0 G L : ℕ} {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (prescribed : FreeBinaryShift 4 → Site 4 → Option (AnchoredBox P))
    (hprescribed : ∀ x u A, prescribed x u = some A →
      u ∈ A.cells ∧ ∀ v ∈ A.cells, prescribed x v = some A)
    (hlocal : ∀ x u, ∀ᶠ y in 𝓝 x, prescribed y u = prescribed x u)
    (hshift : ∀ g x u, prescribed (shiftFree g x) (g + u) =
      (prescribed x u).map (AnchoredBox.translate g))
    (certificates : ∀ x u, DirectionalResidualCertificate P M movie g0 K B0 G
      ((F.boxAt x u).translate (-(F.boxAt x u).lower)) (F.residualCells prescribed x u))
    (filler : DirectionalFillerAt P M movie g0 K B0 G L) (hsize : L ≤ gap) :
    HasContinuousTiling P := by
  apply F.hasContinuousTiling_of_box_fillings prescribed hprescribed hlocal hshift
  intro x u _
  apply (certificates x u).fill filler
  intro i
  have hw := (F.boxAt_width x u i).1
  have hl : (L : ℤ) ≤ gap := by exact_mod_cast hsize
  change (L : ℤ) ≤ (-(F.boxAt x u).lower i + (F.boxAt x u).upper i) -
    (-(F.boxAt x u).lower i + (F.boxAt x u).lower i)
  omega

end ContinuousRectangleTilings

end

/-!
# Positive pair clearance from sparse private palette indices

Use physical slot `3*color+1`. A halo of width G fits in the corresponding
three-slot block when G does not exceed one pitch. Actual global palette
separation of the halos gives the literal SeparatedBy G condition required
by the directional filler, including exchanged face/run directions.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical







theorem HalfOpenLatticeBox.separatedBy_zero_of_disjoint {d : ℕ} {B C : HalfOpenLatticeBox d}
    (hB : ∀ i, B.lower i < B.upper i) (hC : ∀ i, C.lower i < C.upper i)
    (hd : Disjoint B.cells C.cells) : B.SeparatedBy C 0 := by
  by_contra hn
  have hBC (i : Fin d) : C.lower i < B.upper i := by
    by_contra h
    exact hn ⟨i, Or.inl (by omega)⟩
  have hCB (i : Fin d) : B.lower i < C.upper i := by
    by_contra h
    exact hn ⟨i, Or.inr (by omega)⟩
  let z : Site d := fun i => max (B.lower i) (C.lower i)
  have hzB : z ∈ B.cells := fun i => ⟨le_max_left _ _, max_lt (hB i) (hBC i)⟩
  have hzC : z ∈ C.cells := fun i => ⟨le_max_right _ _, max_lt (hCB i) (hC i)⟩
  exact Set.disjoint_left.mp hd hzB hzC

theorem separatedBy_of_disjoint_paletteHalos {d guard : ℕ} {B C : HalfOpenLatticeBox d}
    (hB : ∀ i, B.lower i < B.upper i) (hC : ∀ i, C.lower i < C.upper i)
    (hd : Disjoint (paletteHalo B guard).cells (paletteHalo C guard).cells) :
    B.SeparatedBy C (guard : ℤ) := by
  have hg : (0 : ℤ) ≤ guard := Nat.cast_nonneg _
  obtain ⟨i, h | h⟩ := HalfOpenLatticeBox.separatedBy_zero_of_disjoint
    (B := paletteHalo B guard) (C := paletteHalo C guard)
    (fun i => by have h := hB i; change B.lower i - (guard : ℤ) < B.upper i + (guard : ℤ); omega)
    (fun i => by have h := hC i; change C.lower i - (guard : ℤ) < C.upper i + (guard : ℤ); omega) hd
  · exact ⟨i, Or.inl (by change B.upper i + (guard : ℤ) + 0 ≤ C.lower i - (guard : ℤ) at h; omega)⟩
  · exact ⟨i, Or.inr (by change C.upper i + (guard : ℤ) + 0 ≤ B.lower i - (guard : ℤ) at h; omega)⟩

theorem paletteHalo_point_near_original {d guard : ℕ} {B : HalfOpenLatticeBox d}
    (hB : ∀ i, B.lower i < B.upper i) {z : Site d} (hz : z ∈ (paletteHalo B guard).cells) :
    ∃ w ∈ B.cells, CoordinateDistLE guard z w := by
  let w : Site d := fun i => max (B.lower i) (min (z i) (B.upper i - 1))
  have hg : (0 : ℤ) ≤ guard := Nat.cast_nonneg _
  refine ⟨w, ?_, ?_⟩
  · intro i
    have hp := hB i
    have hm : w i ≤ B.upper i - 1 := max_le (by omega) (min_le_right _ _)
    exact ⟨le_max_left _ _, by omega⟩
  · intro i
    have hp := hz i
    change B.lower i - (guard : ℤ) ≤ z i ∧ z i < B.upper i + (guard : ℤ) at hp
    have hlow : z i - (guard : ℤ) ≤ w i :=
      (le_min (by omega) (by omega)).trans (le_max_right _ _)
    have hhigh : w i ≤ z i + (guard : ℤ) := max_le (by omega) ((min_le_left _ _).trans (by omega))
    rw [abs_le]
    exact ⟨by omega, by omega⟩

theorem sparse_palette_guard_le_scale {nearFactor gap colors extent pitch clearance guard : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (hcolors : 0 < colors) (hg : guard ≤ pitch)
    (hbudget : extent + guard + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap) :
    guard ≤ F.scale := by
  have hm := Nat.mul_le_mul_right (3 * pitch) (show 1 ≤ colors by omega)
  have hs := F.gap_lt_width
  dsimp only [paletteTubeRadius] at hbudget
  nlinarith

theorem actual_sparse_palette_separatedBy
    {nearFactor gap A R extent colors pitch clearance guard s t : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    {B C : HalfOpenLatticeBox 4} {a b p q : Site 4} {kind₁ kind₂ : CoreRodPaletteKind}
    (hB : CoreRodPalette B a (extent : ℤ) (pitch : ℤ) (clearance : ℤ) (3 * s + 1) kind₁)
    (hC : CoreRodPalette C b (extent : ℤ) (pitch : ℤ) (clearance : ℤ) (3 * t + 1) kind₂)
    (hBpos : ∀ i, B.lower i < B.upper i) (hCpos : ∀ i, C.lower i < C.upper i)
    (hvalid : kind₂.IsProper) (hs : s < colors) (ht : t < colors)
    (hlevelsB : ∀ i, a i ∈ actualEndpointLevels F x A p i)
    (hlevelsC : ∀ i, b i ∈ actualEndpointLevels F x A q i)
    (hnearB : ∀ z ∈ B.cells, CoordinateDistLE (R * F.scale) z p)
    (hnearC : ∀ z ∈ C.cells, CoordinateDistLE (R * F.scale) z q)
    (hindices : CoordinateDistLE ((2 * (R + 1)) * F.scale) q p → s ≠ t)
    (hfactor : 2 * A + 2 * (R + 1) ≤ nearFactor) (hclear : extent + guard ≤ clearance)
    (hguard : guard ≤ pitch)
    (hbudget : extent + guard + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap) :
    B.SeparatedBy C (guard : ℤ) := by
  have hgscale := sparse_palette_guard_le_scale F (by omega : 0 < colors) hguard hbudget
  have hHaloNear {D : HalfOpenLatticeBox 4} {anchor : Site 4}
      (hpos : ∀ i, D.lower i < D.upper i)
      (hnear : ∀ z ∈ D.cells, CoordinateDistLE (R * F.scale) z anchor) :
      ∀ z ∈ (paletteHalo D guard).cells, CoordinateDistLE ((R + 1) * F.scale) z anchor := by
    intro z hz
    obtain ⟨w, hw, hzw⟩ := paletteHalo_point_near_original hpos hz
    exact (hzw.triangle (hnear w hw)).mono (by nlinarith)
  apply separatedBy_of_disjoint_paletteHalos hBpos hCpos
  exact actual_coreRodPalette_disjoint F x (hB.sparse_halo hguard) (hC.sparse_halo hguard)
    hvalid hs ht hlevelsB hlevelsC (hHaloNear hBpos hnearB) (hHaloNear hCpos hnearC)
    hindices hfactor hclear hbudget

end ContinuousRectangleTilings

end

/-!
# Enlarged actual endpoint atlases for compact inverse components

The atlas radius is explicit. In particular radius five covers the radius
three atlas of every compact inverse component, whose corner moves at most
two coarse scales from the original core. Marking reach nine scales sees
all endpoint planes used by that enlarged atlas.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem actual_local_family_chart_contains_atlas {nearFactor gap reach margin A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hreach : A * F.scale ≤ reach) :
    nearbyAssignedBoxes F x A (localCatalogueFamily F x R phase reach margin hexcl owner q).family.origin ⊆
      localWitnessBoxes F x R phase reach owner := by
  let T := localCatalogueFamily F x R phase reach margin hexcl owner q
  have hzero := T.index_mem T.family.zeroIndex
  have hzeroI := (Finset.mem_filter.mp hzero).1
  have hoff : offsetVector T.family.zeroIndex = 0 := by
    funext i
    simp [offsetVector, AlignedAnchorClass.zeroIndex]
  have hlowerI : T.lower ∈ runGeometryCells (actualOwnerIndexDomain F x R phase owner) := by
    rw [hoff, add_zero] at hzeroI
    exact hzeroI
  have hzeroCube : (0 : Site 4) ∈ latticeCube 4 1 := (mem_latticeCube 0).mpr (by intro i; simp)
  have hProfile : T.lower ∈ ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner) := by
    simpa only [add_zero] using mem_ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner) hlowerI hzeroCube
  intro B hB
  obtain ⟨s, hs, hnear⟩ := nearbyAssignedBoxes_site_witness F x A T.family.origin hB
  have hn : CoordinateDistLE reach s (periodicGridAnchor R phase T.lower) := by
    rw [← T.origin_eq]
    exact hnear.mono hreach
  have hm := actualWitnessChart_complete (F.boxAt x) R phase reach
    (ownerProfileOrigins (actualOwnerIndexDomain F x R phase owner)) hProfile hn
  simpa only [hs] using hm

theorem ActualAlignedFiber.assembled_endpoints_avoid_atlas
    {d nearFactor gap reach margin meshBound A : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {R : Box d} {phase : Offset R} {S : Finset (Site d)} {chart : Finset (HalfOpenLatticeBox d)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site d)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : (A + 4) * F.scale ≤ reach) (hnormal : margin + meshBound + 1 ≤ reach) :
    ∀ i level, level ∈ actualEndpointLevels F x A T.family.origin i →
      (margin : ℤ) < |T.family.origin i - level| ∧
        (margin : ℤ) < |T.family.assembledBox.upper i - level| := by
  intro i level hlevel
  have boundary (t : Offset T.family.count) (upper : Bool) :
      (margin : ℤ) < |level - (if upper then (T.family.copyBox t).upper i else (T.family.copyBox t).lower i)| := by
    let B := macroIndexBlockTranslate (T.lower + offsetVector t) T.shape
    let u := if upper then macroUpperBoundaryOrigin B i else macroLowerBoundaryOrigin B i
    have hunmarked : ¬ MacroGridFaceMarked (F.boxAt x) R phase reach margin u i := by
      cases upper
      · exact macro_final_block_lower_boundary_unmarked (T.copy_class t) i
      · exact macro_final_block_upper_boundary_unmarked (T.copy_class t) i
    have hanchor := T.boundary_grid_anchor_near_origin owner howner hmesh hscale t i upper
    have hfar := actual_unmarked_grid_plane_far F x R phase u T.family.origin i hmesh
      hanchor hreach hnormal hunmarked hlevel
    rw [T.copy_box t]
    cases upper
    · simpa only [u, B, Bool.false_eq_true, if_false, macro_lower_boundary_plane] using hfar
    · simpa only [u, B, if_true, macro_upper_boundary_plane] using hfar
  have hlo := boundary T.family.zeroIndex false
  have hup := boundary (T.family.lastAxisIndex i) true
  simp only [Bool.false_eq_true, if_false, AlignedAnchorClass.copyBox, runGeometryBox,
    AlignedAnchorClass.copyAnchor, AlignedAnchorClass.zeroIndex,
    Int.natCast_zero, zero_mul, add_zero] at hlo
  simp only [if_true, AlignedAnchorClass.lastAxisIndex_upper] at hup
  exact ⟨by simpa only [abs_sub_comm] using hlo, by simpa only [abs_sub_comm] using hup⟩

theorem ActualAlignedFiber.compact_core_avoid_atlas
    {nearFactor gap reach margin meshBound M base h0 padding A : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4}
    {R : Box 4} {phase : Offset R} {S : Finset (Site 4)} {chart : Finset (HalfOpenLatticeBox 4)}
    (T : ActualAlignedFiber (MacroGridFaceMarked (F.boxAt x) R phase reach margin) R phase S chart)
    (owner : Site 4)
    (howner : ∀ t : Offset T.family.count,
      periodicGridAnchor R phase (T.lower + offsetVector t) ∈ (F.boxAt x owner).cells)
    (hchart : nearbyAssignedBoxes F x A T.family.origin ⊆ chart)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : (A + 4) * F.scale ≤ reach) (hnormal : margin + meshBound + 1 ≤ reach)
    (template : VariableRunTemplate T.family M base h0) (hpad : padding ≤ h0) (hmargin : padding ≤ margin) :
    ∀ i level, level ∈ actualEndpointLevels F x A T.family.origin i →
      (padding : ℤ) ≤ |(runGeometryBox T.family.origin template.core).lower i - level| ∧
        (padding : ℤ) ≤ |(runGeometryBox T.family.origin template.core).upper i - level| := by
  have houter := T.assembled_endpoints_avoid_atlas owner howner hmesh hscale hreach hnormal
  apply template.core_endpoint_avoidance (fun i => actualEndpointLevels F x A T.family.origin i) hpad
  · intro i level hl
    have hp : (padding : ℤ) ≤ margin := by exact_mod_cast hmargin
    exact hp.trans (houter i level hl).1.le
  · intro i _ level hl
    have hp : (padding : ℤ) ≤ margin := by exact_mod_cast hmargin
    exact hp.trans (houter i level hl).2.le
  · intro i hi level hl
    obtain ⟨D, hD, hlevel⟩ := (mem_actualEndpointLevels F x A T.family.origin i level).mp hl
    have href := T.family.refinesIncidence_of_chart T.refinement (hchart hD)
    have hcount := template.active_variable i hi
    rcases hlevel with he | he
    · have h := T.family.variable_axis_endpoint_outside D href i hcount false
      simp only [Bool.false_eq_true, if_false] at h
      exact h.imp (fun h => by omega) (fun h => by omega)
    · have h := T.family.variable_axis_endpoint_outside D href i hcount true
      simp only [if_true] at h
      exact h.imp (fun h => by omega) (fun h => by omega)

theorem actual_selected_core_avoid_atlas
    {nearFactor gap reach margin meshBound M base h0 padding A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (R : Box 4) (phase : Offset R)
    (hexcl : MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (owner : Site 4) (q : LocalClassIndex F x R phase reach margin owner)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : (A + 4) * F.scale ≤ reach) (hmarginScale : margin ≤ F.scale)
    (template : VariableRunTemplate
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family M base h0)
    (hpad : padding ≤ h0) (hmargin : padding ≤ margin) :
    let B := runGeometryBox
      (localCatalogueFamily F x R phase reach margin hexcl owner q).family.origin template.core
    ∀ i level, level ∈ actualEndpointLevels F x A B.lower i →
      (padding : ℤ) ≤ |B.lower i - level| ∧ (padding : ℤ) ≤ |B.upper i - level| := by
  apply (localCatalogueFamily F x R phase reach margin hexcl owner q).compact_core_avoid_atlas owner
    (actual_local_family_owner_anchors F x R phase hexcl owner q)
    (actual_local_family_chart_contains_atlas F x R phase hexcl owner q (by nlinarith))
    hmesh hscale hreach (by have hs := F.scale_pos; nlinarith) template hpad hmargin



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



theorem tile_sides_dvd_augmentedRoutingPeriod {d : ℕ} {P : Finset (Box d)} {terminal : ℕ}
    (g0 : ℕ) (h : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ terminal) :
    ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ augmentedRoutingPeriod g0 terminal :=
  fun R hR i => (h R hR i).trans (terminal_dvd_augmentedRoutingPeriod g0 terminal)





















end ContinuousRectangleTilings

end

/-!
# Global medium separation of actual packet-owner fragments

Different requests use the proved sparse private palette geometry; boxes
of one request use its retained internal lane guard. Clipping to any owner
preserves the same literal `SeparatedBy G` certificate.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem HalfOpenLatticeBox.SeparatedBy.weaken_gap {d : ℕ} {B C : HalfOpenLatticeBox d}
    {large small : ℤ} (h : B.SeparatedBy C large) (hg : small ≤ large) : B.SeparatedBy C small := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inl (by omega)⟩
  · exact ⟨i, Or.inr (by omega)⟩

theorem HalfOpenLatticeBox.SeparatedBy.literal_intersections {d : ℕ} {B C : HalfOpenLatticeBox d}
    {G : ℤ} (h : B.SeparatedBy C G) (D E : HalfOpenLatticeBox d) :
    (literalBoxIntersection B D).SeparatedBy (literalBoxIntersection C E) G := by
  obtain ⟨i, h | h⟩ := h
  · refine ⟨i, Or.inl ?_⟩
    change min _ _ + G ≤ max _ _
    have hmin : min (B.upper i) (D.upper i) ≤ B.upper i := min_le_left _ _
    have hmax : C.lower i ≤ max (C.lower i) (E.lower i) := le_max_left _ _
    omega
  · refine ⟨i, Or.inr ?_⟩
    change min _ _ + G ≤ max _ _
    have hmin : min (C.upper i) (E.upper i) ≤ C.upper i := min_le_left _ _
    have hmax : B.lower i ≤ max (B.lower i) (D.lower i) := le_max_left _ _
    omega





end ContinuousRectangleTilings

end

/-!
# Actual finite packet overlays give literal directional residuals

The hole labels are the real packet/carrier labels whose actual owner
intersection is nonempty. Their charge sum is the original packet owner
vector. Fixed carrier-count bounds reindex them into `Fin K` while the
residual remains the literal complement of the positive packet overlay.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap A R extent pitch clearance : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {x : FreeBinaryShift 4} {P : Finset (Box 4)}
    {α : Type*} [Fintype α] {anchor : α → Site 4} {slot : α → ℕ} {kind : α → CoreRodPaletteKind}
    (packet : ∀ a, ActualProtectedPositivePacket F x P A R extent pitch clearance (anchor a) (slot a) (kind a))







omit [Fintype α] in
theorem ActualProtectedPositivePacket.owner_vector_eq_carrier_fragments
    {a : α}
    (T : ActualProtectedPositivePacket F x P A R extent pitch clearance (anchor a) (slot a) (kind a))
    (owner : Site 4) :
    actualCarrierVector F x P T.region (F.boxAt x owner) =
      ∑ k : Fin T.packet.count, finiteRegionCharge P
        (literalBoxIntersection (T.packet.box k) (F.boxAt x owner)).finsetCells := by
  have hd : (↑(Finset.univ : Finset (Fin T.packet.count)) : Set (Fin T.packet.count)).PairwiseDisjoint
      (fun k => (T.packet.box k).finsetCells) := by
    intro k _ l _ hne
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact Set.disjoint_left.mp (T.packet.internal_disjoint hne)
      (((T.packet.box k).mem_finsetCells_iff z).mp hz) (((T.packet.box l).mem_finsetCells_iff z).mp hz')
  have hv := actualCarrierVector_biUnion F x P Finset.univ (fun k => (T.packet.box k).finsetCells) hd (F.boxAt x owner)
  change actualCarrierVector F x P T.region (F.boxAt x owner) = _ at hv
  rw [hv]
  apply Finset.sum_congr rfl
  intro k _
  unfold actualCarrierVector
  rw [actualCarrierFragment_eq_inter F x _ ⟨owner, rfl⟩]
  have hc : (literalBoxIntersection (T.packet.box k) (F.boxAt x owner)).finsetCells =
      (T.packet.box k).finsetCells ∩ runGeometryCells (F.boxAt x owner) := by
    simpa only [runGeometryCells_eq_finsetCells_palette] using
      runGeometryCells_literalBoxIntersection (T.packet.box k) (F.boxAt x owner)
  rw [hc]

theorem packet_owner_fragment_charge_sum (owner : Site 4) :
    (∑ r ∈ activePacketOwnerFragments packet owner, finiteRegionCharge P (packetOwnerFragment packet owner r).finsetCells) =
      ∑ a : α, actualCarrierVector F x P (packet a).region (F.boxAt x owner) := by
  trans ∑ r : PacketCarrierIndex packet, finiteRegionCharge P (packetOwnerFragment packet owner r).finsetCells
  · apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r _ hr
    have hn : ¬ (packetOwnerFragment packet owner r).finsetCells.Nonempty := by
      intro h
      exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simp [finiteRegionCharge]
  · change (∑ r : (Σ a : α, Fin (packet a).packet.count),
        finiteRegionCharge P (packetOwnerFragment packet owner r).finsetCells) = _
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro a _
    exact ((packet a).owner_vector_eq_carrier_fragments owner).symm

theorem activePacketOwnerFragments_card_le (owner : Site 4) :
    (activePacketOwnerFragments packet owner).card ≤ ∑ a : α, (packet a).packet.count := by
  have hc := Finset.card_le_card (Finset.filter_subset
    (fun r : PacketCarrierIndex packet => (packetOwnerFragment packet owner r).finsetCells.Nonempty) Finset.univ)
  simpa only [Finset.card_univ, Fintype.card_sigma, Fintype.card_fin] using hc

theorem packet_owner_fragment_union (owner : Site 4) :
    (activePacketOwnerFragments packet owner).biUnion (fun r => (packetOwnerFragment packet owner r).finsetCells) =
      (F.boxAt x owner).finsetCells ∩ Finset.univ.biUnion (fun a : α => (packet a).region) := by
  ext z
  constructor
  · intro hz
    obtain ⟨r, _, hz⟩ := Finset.mem_biUnion.mp hz
    have hz' := (mem_literalBoxIntersection _ _ z).mp (((packetOwnerFragment packet owner r).mem_finsetCells_iff z).mp hz)
    exact Finset.mem_inter.mpr ⟨((F.boxAt x owner).mem_finsetCells_iff z).mpr hz'.2,
      Finset.mem_biUnion.mpr ⟨r.1, Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨r.2, Finset.mem_univ _, (((packet r.1).packet.box r.2).mem_finsetCells_iff z).mpr hz'.1⟩⟩⟩
  · intro hz
    obtain ⟨hzH, hzU⟩ := Finset.mem_inter.mp hz
    obtain ⟨a, _, hzU⟩ := Finset.mem_biUnion.mp hzU
    obtain ⟨k, _, hzB⟩ := Finset.mem_biUnion.mp hzU
    have hfrag : z ∈ (packetOwnerFragment packet owner ⟨a, k⟩).finsetCells := by
      apply (HalfOpenLatticeBox.mem_finsetCells_iff _ _).mpr
      exact (mem_literalBoxIntersection _ _ z).mpr
        ⟨(((packet a).packet.box k).mem_finsetCells_iff z).mp hzB, ((F.boxAt x owner).mem_finsetCells_iff z).mp hzH⟩
    exact Finset.mem_biUnion.mpr ⟨⟨a, k⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨z, hfrag⟩⟩, hfrag⟩

theorem exists_directionalResidualCertificate_of_actual_packets
    (M : ℕ) (movie : Fin 4) (g0 K B0 G : ℕ) (owner : Site 4)
    (holeKind : PacketCarrierIndex packet → DirectionalHoleKind movie)
    (hcount : (∑ a : α, (packet a).packet.count) ≤ K)
    (hadmissible : ∀ r ∈ activePacketOwnerFragments packet owner,
      DirectionalHoleAdmissible (F.boxAt x owner) (packetOwnerFragment packet owner r) movie M g0 B0 G (holeKind r))
    (hsep : (activePacketOwnerFragments packet owner : Set (PacketCarrierIndex packet)).Pairwise fun r s =>
      (packetOwnerFragment packet owner r).SeparatedBy (packetOwnerFragment packet owner s) (G : ℤ))
    (hvector : (∑ a : α, actualCarrierVector F x P (packet a).region (F.boxAt x owner)) =
      finiteRegionCharge P (F.boxAt x owner).finsetCells) :
    Nonempty (DirectionalResidualCertificate P M movie g0 K B0 G (F.boxAt x owner)
      ((F.boxAt x owner).finsetCells \ Finset.univ.biUnion (fun a : α => (packet a).region))) := by
  have hc := (activePacketOwnerFragments_card_le packet owner).trans hcount
  have hb := (packet_owner_fragment_charge_sum packet owner).trans hvector
  have certificate := exists_directionalResidualCertificate_of_balanced_holes P M movie g0 K B0 G
    (F.boxAt x owner) (activePacketOwnerFragments packet owner) (packetOwnerFragment packet owner) holeKind hc hadmissible hsep hb
  have hres : (F.boxAt x owner).finsetCells \
      (activePacketOwnerFragments packet owner).biUnion (fun r => (packetOwnerFragment packet owner r).finsetCells) =
      (F.boxAt x owner).finsetCells \ Finset.univ.biUnion (fun a : α => (packet a).region) := by
    rw [packet_owner_fragment_union]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  rwa [hres] at certificate

end

end ContinuousRectangleTilings

end

/-!
# Finite local codes for the actual joint private colors

Candidate descriptors admit a global finite catalogue at each fixed
regulated scale. Restricting bounded private colors to that catalogue on
a finite relative cube gives a finite, locally constant, equivariant key.
This catalogue is used for coherent selection only; physical carrier-count
and bounded-width constants continue to be chosen before `G` and scale.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

theorem exists_jointPalettePotentialCatalogue
    {nearFactor gap reach components vertices : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (R : Box 4) (margin : ℕ)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin)) :
    ∃ catalogue : Finset ℕ, ∀ x p,
      jointPalettePotentialRequests F R reach margin components vertices x p ⊆ catalogue := by
  obtain ⟨old, hold⟩ := exists_actualRunCandidateCatalogue F R margin hmesh hexcl
  refine ⟨old.biUnion (fun k => (Finset.univ : Finset (JointPaletteDecoration components vertices)).image
    (decoratedPaletteCode k)), ?_⟩
  intro x p k hk
  obtain ⟨code, hc, hk⟩ := Finset.mem_biUnion.mp hk
  exact Finset.mem_biUnion.mpr ⟨code, hold x p hc, hk⟩







theorem coloredRequestLocalCode_isLocallyConstant
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ) (window colors : ℕ) (catalogue : Finset ℕ)
    (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    (hrequests : ∀ p, IsLocallyConstant (fun x => requests x p))
    (hcolor : ∀ p k, IsLocallyConstant (fun x => color x p k)) (p : Site 4) :
    IsLocallyConstant (fun x => coloredRequestLocalCode requests color window colors catalogue hbound x p) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hr (delta : ↥(latticeCube 4 window)) : ∀ᶠ y in 𝓝 x,
      requests y (p + delta.val) = requests x (p + delta.val) := (hrequests _).eventually_eq x
  have hc (delta : ↥(latticeCube 4 window)) (code : ↥catalogue) : ∀ᶠ y in 𝓝 x,
      color y (p + delta.val) code.val = color x (p + delta.val) code.val := (hcolor _ _).eventually_eq x
  filter_upwards [Filter.eventually_all.mpr hr, Filter.eventually_all.mpr
    (fun delta => Filter.eventually_all.mpr (hc delta))] with y hy hyc
  funext delta code
  simp only [coloredRequestLocalCode, hy delta, hyc delta code]

theorem coloredRequestLocalCode_translate
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ)
    (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ) (window colors : ℕ) (catalogue : Finset ℕ)
    (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    (hrequests : ∀ g x p, requests (shiftFree g x) (g + p) = requests x p)
    (hcolor : ∀ g x p k, color (shiftFree g x) (g + p) k = color x p k)
    (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) :
    coloredRequestLocalCode requests color window colors catalogue hbound (shiftFree g x) (g + p) =
      coloredRequestLocalCode requests color window colors catalogue hbound x p := by
  funext delta code
  have hp : g + p + delta.val = g + (p + delta.val) := by abel
  simp only [coloredRequestLocalCode, hp, hrequests, hcolor]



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





theorem atAnchor_region {nearFactor gap A R : ℕ} (T : RelativeProtectedPacket P movie window extent pitch clearance)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (anchor : Site 4)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ i, anchor i + T.center i ∈ actualEndpointLevels F x A anchor i) :
    (T.atAnchor F x anchor hwindow hreal).region = T.positiveRegion.atAnchor anchor :=
  T.geometry.translate_region anchor

end RelativeProtectedPacket





end ContinuousRectangleTilings

end

/-!
# A locally finite positive overlay

Relative finite tile lists with a common support bound determine a partial
tiling.  Compatibility is only required where actual translated tiles meet.
The assignment is canonical even when one physical tile has several labels.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

variable {d : ℕ} {P : Finset (Box d)}





theorem RelativeTilesCompatible.unique
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)}
    (hc : RelativeTilesCompatible tiles) {x : FreeBinaryShift d} {u : Site d}
    {A B : AnchoredBox P} (hA : RelativeTilesCover tiles x u A)
    (hB : RelativeTilesCover tiles x u B) : A = B := by
  obtain ⟨p, C, hC, rfl, huC⟩ := hA
  obtain ⟨q, D, hD, rfl, huD⟩ := hB
  exact hc x p q C D hC hD u huC huD



theorem positiveTileAssignment_eq_some_iff
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)}
    (hc : RelativeTilesCompatible tiles) (x : FreeBinaryShift d) (u : Site d)
    (A : AnchoredBox P) :
    positiveTileAssignment tiles x u = some A ↔ RelativeTilesCover tiles x u A := by
  unfold positiveTileAssignment
  split_ifs with h
  · constructor
    · intro he
      exact (Option.some.inj he) ▸ h.choose_spec
    · intro hA
      exact congrArg some (hc.unique h.choose_spec hA)
  · simp only [false_iff]
    exact fun hA => h ⟨A, hA⟩

theorem positiveTileAssignment_none_iff
    (tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P))
    (x : FreeBinaryShift d) (u : Site d) :
    positiveTileAssignment tiles x u = none ↔ ¬ ∃ A, RelativeTilesCover tiles x u A := by
  unfold positiveTileAssignment
  split_ifs <;> simp_all

theorem positiveTileAssignment_closure
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)}
    (hc : RelativeTilesCompatible tiles) {x : FreeBinaryShift d} {u : Site d}
    {A : AnchoredBox P} (hA : positiveTileAssignment tiles x u = some A) :
    u ∈ A.cells ∧ ∀ v ∈ A.cells, positiveTileAssignment tiles x v = some A := by
  obtain ⟨p, B, hB, he, hu⟩ := (positiveTileAssignment_eq_some_iff hc x u A).mp hA
  exact ⟨hu, fun v hv => (positiveTileAssignment_eq_some_iff hc x v A).mpr ⟨p, B, hB, he, hv⟩⟩

theorem positiveTileAssignment_congr
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)}
    (hc : RelativeTilesCompatible tiles) {x y : FreeBinaryShift d} {u : Site d}
    (he : ∀ A, RelativeTilesCover tiles x u A ↔ RelativeTilesCover tiles y u A) :
    positiveTileAssignment tiles x u = positiveTileAssignment tiles y u := by
  cases hx : positiveTileAssignment tiles x u with
  | none =>
    symm
    apply (positiveTileAssignment_none_iff tiles y u).mpr
    rintro ⟨A, hA⟩
    exact (positiveTileAssignment_none_iff tiles x u).mp hx ⟨A, (he A).mpr hA⟩
  | some A =>
    symm
    exact (positiveTileAssignment_eq_some_iff hc y u A).mpr
      ((he A).mp ((positiveTileAssignment_eq_some_iff hc x u A).mp hx))

theorem relativeTilesCover_anchor_near
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)} {window : ℕ}
    (hb : ∀ x p B, B ∈ tiles x p → ∀ z ∈ B.cells, z ∈ latticeCube d window)
    {x : FreeBinaryShift d} {u p : Site d} {B : AnchoredBox P}
    (hB : B ∈ tiles x p) (hu : u ∈ (B.translate p).cells) :
    p - u ∈ latticeCube d window := by
  have he : p + (u - p) = u := by abel
  have hz : u - p ∈ B.cells := (B.mem_translate_iff p (u - p)).mp (he.symm ▸ hu)
  have hn := neg_mem_latticeCube (hb x p B hB (u - p) hz)
  simpa only [neg_sub] using hn

theorem positiveTileAssignment_isLocallyConstant
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)} {window : ℕ}
    (hc : RelativeTilesCompatible tiles)
    (hb : ∀ x p B, B ∈ tiles x p → ∀ z ∈ B.cells, z ∈ latticeCube d window)
    (hl : ∀ p, IsLocallyConstant (fun x => tiles x p)) (u : Site d) :
    IsLocallyConstant (fun x => positiveTileAssignment tiles x u) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hf (delta : ↥(latticeCube d window)) :
      ∀ᶠ y in 𝓝 x, tiles y (u + delta.val) = tiles x (u + delta.val) :=
    (hl _).eventually_eq x
  filter_upwards [Filter.eventually_all.mpr hf] with y hy
  apply positiveTileAssignment_congr hc
  intro A
  constructor
  · rintro ⟨p, B, hB, he, hu⟩
    have hd := relativeTilesCover_anchor_near hb hB (he ▸ hu)
    have hp : u + (p - u) = p := by abel
    have hlist := hy ⟨p - u, hd⟩
    rw [hp] at hlist
    exact ⟨p, B, hlist ▸ hB, he, hu⟩
  · rintro ⟨p, B, hB, he, hu⟩
    have hd := relativeTilesCover_anchor_near hb hB (he ▸ hu)
    have hp : u + (p - u) = p := by abel
    have hlist := hy ⟨p - u, hd⟩
    rw [hp] at hlist
    exact ⟨p, B, hlist.symm ▸ hB, he, hu⟩

theorem relativeTilesCover_shift
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)}
    (hs : ∀ g x p, tiles (shiftFree g x) (g + p) = tiles x p)
    (g : Site d) (x : FreeBinaryShift d) (u : Site d) (A : AnchoredBox P)
    (hA : RelativeTilesCover tiles x u A) :
    RelativeTilesCover tiles (shiftFree g x) (g + u) (A.translate g) := by
  obtain ⟨p, B, hB, rfl, hu⟩ := hA
  exact ⟨g + p, B, by simpa only [hs] using hB,
    B.translate_add g p, ((B.translate p).mem_translate_iff g u).mpr hu⟩

theorem positiveTileAssignment_translate
    {tiles : FreeBinaryShift d → Site d → Finset (AnchoredBox P)}
    (hc : RelativeTilesCompatible tiles)
    (hs : ∀ g x p, tiles (shiftFree g x) (g + p) = tiles x p)
    (g : Site d) (x : FreeBinaryShift d) (u : Site d) :
    positiveTileAssignment tiles (shiftFree g x) (g + u) =
      (positiveTileAssignment tiles x u).map (AnchoredBox.translate g) := by
  cases hx : positiveTileAssignment tiles x u with
  | some A =>
    simp only [Option.map_some]
    exact (positiveTileAssignment_eq_some_iff hc _ _ _).mpr
      (relativeTilesCover_shift hs g x u A ((positiveTileAssignment_eq_some_iff hc _ _ _).mp hx))
  | none =>
    simp only [Option.map_none]
    apply (positiveTileAssignment_none_iff tiles _ _).mpr
    rintro ⟨A, p, B, hB, rfl, hu⟩
    have hp : g + (p - g) = p := by abel
    have hBo : B ∈ tiles x (p - g) := by
      rw [← hs g x (p - g), hp]
      exact hB
    have he : (B.translate (p - g)).translate g = B.translate p := by
      rw [B.translate_add g (p - g), hp]
    have huo : u ∈ (B.translate (p - g)).cells :=
      ((B.translate (p - g)).mem_translate_iff g u).mp (he.symm ▸ hu)
    exact (positiveTileAssignment_none_iff tiles x u).mp hx
      ⟨B.translate (p - g), p - g, B, hBo, rfl, huo⟩

/- The finite tiling choice is made in relative coordinates.  Thus it
depends on the region alone, including when two certificates prove tilability. -/


theorem finitePositiveTileList_spec {U : Finset (Site d)} (h : FiniteRegionTiling P U) :
    ((finitePositiveTileList (P := P) U : Finset (AnchoredBox P)) : Set (AnchoredBox P)).PairwiseDisjoint
      AnchoredBox.finsetCells ∧
    (finitePositiveTileList (P := P) U).biUnion AnchoredBox.finsetCells = U := by
  simpa only [finitePositiveTileList, dif_pos h] using h.choose_spec

theorem finitePositiveTileList_subset {U : Finset (Site d)} (h : FiniteRegionTiling P U)
    {B : AnchoredBox P} (hB : B ∈ finitePositiveTileList (P := P) U) : B.finsetCells ⊆ U := by
  intro z hz
  rw [← (finitePositiveTileList_spec h).2]
  exact Finset.mem_biUnion.mpr ⟨B, hB, hz⟩

theorem finitePositiveTileList_compatible
    (regions : FreeBinaryShift d → Site d → Finset (Site d))
    (ht : ∀ x p, FiniteRegionTiling P (regions x p))
    (hd : ∀ x p q, p ≠ q → Disjoint ((regions x p).image (fun z => p + z))
      ((regions x q).image (fun z => q + z))) :
    RelativeTilesCompatible (fun x p => finitePositiveTileList (P := P) (regions x p)) := by
  intro x p q B C hB hC u huB huC
  have hbu : u - p ∈ B.finsetCells := by
    apply (B.mem_finsetCells_iff _).mpr
    have he : p + (u - p) = u := by abel
    exact (B.mem_translate_iff p (u - p)).mp (he.symm ▸ huB)
  have hcu : u - q ∈ C.finsetCells := by
    apply (C.mem_finsetCells_iff _).mpr
    have he : q + (u - q) = u := by abel
    exact (C.mem_translate_iff q (u - q)).mp (he.symm ▸ huC)
  by_cases hpq : p = q
  · subst q
    have he : B = C := by
      by_contra hne
      exact Finset.disjoint_left.mp ((finitePositiveTileList_spec (ht x p)).1 hB hC hne) hbu hcu
    exact congrArg (AnchoredBox.translate p) he
  · exfalso
    have hpu : u ∈ (regions x p).image (fun z => p + z) :=
      Finset.mem_image.mpr ⟨u - p, finitePositiveTileList_subset (ht x p) hB hbu, by abel⟩
    have hqu : u ∈ (regions x q).image (fun z => q + z) :=
      Finset.mem_image.mpr ⟨u - q, finitePositiveTileList_subset (ht x q) hC hcu, by abel⟩
    exact Finset.disjoint_left.mp (hd x p q hpq) hpu hqu

theorem finitePositiveTileList_cover_iff
    (regions : FreeBinaryShift d → Site d → Finset (Site d))
    (ht : ∀ x p, FiniteRegionTiling P (regions x p)) (x : FreeBinaryShift d) (u : Site d) :
    (∃ A, RelativeTilesCover (fun y p => finitePositiveTileList (P := P) (regions y p)) x u A) ↔
      ∃ p, u ∈ (regions x p).image (fun z => p + z) := by
  constructor
  · rintro ⟨A, p, B, hB, rfl, hu⟩
    have he : p + (u - p) = u := by abel
    have hBu := (B.mem_finsetCells_iff _).mpr
      ((B.mem_translate_iff p (u - p)).mp (he.symm ▸ hu))
    exact ⟨p, Finset.mem_image.mpr ⟨u - p, finitePositiveTileList_subset (ht x p) hB hBu, he⟩⟩
  · rintro ⟨p, hu⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
    rw [← (finitePositiveTileList_spec (ht x p)).2] at hz
    obtain ⟨B, hB, hz⟩ := Finset.mem_biUnion.mp hz
    exact ⟨B.translate p, p, B, hB, rfl,
      (B.mem_translate_iff p z).mpr ((B.mem_finsetCells_iff _).mp hz)⟩

/-- An actual family of disjoint positive finite regions supplies every
partial-tiling hypothesis needed by regulated residual assembly. -/
theorem exists_positive_overlay_assignment
    (regions : FreeBinaryShift d → Site d → Finset (Site d)) (window : ℕ)
    (ht : ∀ x p, FiniteRegionTiling P (regions x p))
    (hb : ∀ x p z, z ∈ regions x p → z ∈ latticeCube d window)
    (hd : ∀ x p q, p ≠ q → Disjoint ((regions x p).image (fun z => p + z))
      ((regions x q).image (fun z => q + z)))
    (hl : ∀ p, IsLocallyConstant (fun x => regions x p))
    (hs : ∀ g x p, regions (shiftFree g x) (g + p) = regions x p) :
    ∃ prescribed : FreeBinaryShift d → Site d → Option (AnchoredBox P),
      (∀ x u A, prescribed x u = some A → u ∈ A.cells ∧ ∀ v ∈ A.cells, prescribed x v = some A) ∧
      (∀ u, IsLocallyConstant (fun x => prescribed x u)) ∧
      (∀ g x u, prescribed (shiftFree g x) (g + u) = (prescribed x u).map (AnchoredBox.translate g)) ∧
      (∀ x u, prescribed x u = none ↔ ¬ ∃ p, u ∈ (regions x p).image (fun z => p + z)) := by
  let tiles := fun x p => finitePositiveTileList (P := P) (regions x p)
  have hc : RelativeTilesCompatible tiles := finitePositiveTileList_compatible regions ht hd
  refine ⟨positiveTileAssignment tiles, ?_, ?_, ?_, ?_⟩
  · intro x u A hA
    exact positiveTileAssignment_closure hc hA
  · intro u
    apply positiveTileAssignment_isLocallyConstant hc (window := window)
    · intro x p B hB z hz
      exact hb x p z (finitePositiveTileList_subset (ht x p) hB ((B.mem_finsetCells_iff z).mpr hz))
    · intro p
      exact (hl p).comp (finitePositiveTileList (P := P))
  · exact positiveTileAssignment_translate hc (by intro g x p; dsimp [tiles]; rw [hs])
  · intro x u
    rw [positiveTileAssignment_none_iff, finitePositiveTileList_cover_iff regions ht]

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







theorem center_mem (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    {U : RelativeProtectedPacket P movie window extent pitch clearance} (hU : U ∈ T.packets) :
    U.center ∈ T.centers := Finset.mem_image.mpr ⟨U, hU, rfl⟩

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
# The global positive field from selected protected packet families

Actual endpoint witnesses and sparse private indices imply disjointness
between different source anchors. Within one source, the normalized whole
family retains its disjointness certificate. The resulting positive field
therefore gives a continuous equivariant prescribed tile assignment.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

theorem protected_family_cross_anchor_disjoint
    {nearFactor gap A R window extent colors pitch clearance guard : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hproper : ∀ x p U, U ∈ (family x p).packets → U.kind.IsProper)
    (hslots : ∀ x p U, U ∈ (family x p).packets → ∃ c < colors, U.slot = 3 * c + 1)
    (hindices : ∀ x p q U V, U ∈ (family x p).packets → V ∈ (family x q).packets →
      p ≠ q → CoordinateDistLE ((2 * (R + 1)) * F.scale) q p → U.slot ≠ V.slot)
    (hfactor : 2 * A + 2 * (R + 1) ≤ nearFactor)
    (hclear : extent + guard ≤ clearance) (hguard : guard ≤ pitch)
    (hbudget : extent + guard + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap)
    (x : FreeBinaryShift 4) (p q : Site 4) (hpq : p ≠ q) :
    Disjoint ((family x p).positiveRegion.atAnchor p) ((family x q).positiveRegion.atAnchor q) := by
  apply Finset.disjoint_left.mpr
  intro z hzp hzq
  rw [RelativeProtectedPacketFamily.atAnchor_region] at hzp hzq
  obtain ⟨U, hU, hzU⟩ := Finset.mem_biUnion.mp hzp
  obtain ⟨V, hV, hzV⟩ := Finset.mem_biUnion.mp hzq
  let S := U.atAnchor F x p hwindow (hreal x p U hU)
  let T := V.atAnchor F x q hwindow (hreal x q V hV)
  have hzS : z ∈ S.region := by
    change z ∈ (U.atAnchor F x p hwindow (hreal x p U hU)).region
    rw [U.atAnchor_region]
    exact hzU
  have hzT : z ∈ T.region := by
    change z ∈ (V.atAnchor F x q hwindow (hreal x q V hV)).region
    rw [V.atAnchor_region]
    exact hzV
  obtain ⟨k, _, hzk⟩ := Finset.mem_biUnion.mp hzS
  obtain ⟨l, _, hzl⟩ := Finset.mem_biUnion.mp hzT
  have hzk' := ((S.packet.box k).mem_finsetCells_iff z).mp hzk
  have hzl' := ((T.packet.box l).mem_finsetCells_iff z).mp hzl
  obtain ⟨c, hc, hec⟩ := hslots x p U hU
  obtain ⟨e, he, hee⟩ := hslots x q V hV
  have hSk : CoreRodPalette (S.packet.box k) S.center (extent : ℤ) (pitch : ℤ)
      (clearance : ℤ) (3 * c + 1) U.kind := by
    rw [← hec]
    exact S.packet.palette k
  have hTl : CoreRodPalette (T.packet.box l) T.center (extent : ℤ) (pitch : ℤ)
      (clearance : ℤ) (3 * e + 1) V.kind := by
    rw [← hee]
    exact T.packet.palette l
  have hsep := actual_sparse_palette_separatedBy F x hSk hTl
    (fun i => lt_of_le_of_lt (hzk' i).1 (hzk' i).2)
    (fun i => lt_of_le_of_lt (hzl' i).1 (hzl' i).2)
    (hproper x q V hV) hc he S.levels T.levels (S.near k) (T.near l)
    (fun hclose hce => hindices x p q U V hU hV hpq hclose (by rw [hec, hee, hce]))
    hfactor hclear hguard hbudget
  exact Finset.disjoint_left.mp (hsep.disjoint_finsetCells (Nat.cast_nonneg _)) hzk hzl

theorem exists_protected_family_overlay_assignment
    {nearFactor gap A R window extent colors pitch clearance guard : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hproper : ∀ x p U, U ∈ (family x p).packets → U.kind.IsProper)
    (hslots : ∀ x p U, U ∈ (family x p).packets → ∃ c < colors, U.slot = 3 * c + 1)
    (hindices : ∀ x p q U V, U ∈ (family x p).packets → V ∈ (family x q).packets →
      p ≠ q → CoordinateDistLE ((2 * (R + 1)) * F.scale) q p → U.slot ≠ V.slot)
    (hfactor : 2 * A + 2 * (R + 1) ≤ nearFactor)
    (hclear : extent + guard ≤ clearance) (hguard : guard ≤ pitch)
    (hbudget : extent + guard + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap)
    (hl : ∀ p, IsLocallyConstant (fun x => family x p))
    (hs : ∀ g x p, family (shiftFree g x) (g + p) = family x p) :
    ∃ prescribed : FreeBinaryShift 4 → Site 4 → Option (AnchoredBox P),
      (∀ x u B, prescribed x u = some B → u ∈ B.cells ∧ ∀ v ∈ B.cells, prescribed x v = some B) ∧
      (∀ u, IsLocallyConstant (fun x => prescribed x u)) ∧
      (∀ g x u, prescribed (shiftFree g x) (g + u) = (prescribed x u).map (AnchoredBox.translate g)) ∧
      (∀ x u, prescribed x u = none ↔ ¬ ∃ p, u ∈ (family x p).positiveRegion.atAnchor p) := by
  apply exists_positive_overlay_assignment (fun x p => (family x p).positiveRegion.region) window
  · exact fun x p => (family x p).positiveRegion.tiling
  · exact fun x p => (family x p).positiveRegion.bound
  · exact protected_family_cross_anchor_disjoint F family hwindow hreal hproper hslots hindices
      hfactor hclear hguard hbudget
  · exact fun p => (hl p).comp (fun T => T.positiveRegion.region)
  · intro g x p
    rw [hs]

end ContinuousRectangleTilings

end

/-!
# Actual finite owner windows for normalized protected families

Only canonical source anchors within `(R+3)*scale` can meet an owner.
Packing these anchors into actual regulated boxes bounds their number by
the existing scale independent chart bound. Carrier counts multiply by
the per-source bound, with no finite-range-selection cardinal in the bound.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

section

variable {nearFactor gap window extent pitch clearance : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)



theorem mem_positiveFamilyOwnerSources (R : ℕ) (x : FreeBinaryShift 4) (owner p : Site 4) :
    p ∈ positiveFamilyOwnerSources F family R x owner ↔
      CoordinateDistLE ((R + 3) * F.scale) p owner ∧ (family x p).packets.Nonempty := by
  simp only [positiveFamilyOwnerSources, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hp⟩
    exact ⟨by simpa only [CoordinateDistLE, Pi.add_apply, add_sub_cancel_left]
      using (mem_latticeCube z).mp hz, hp⟩
  · rintro ⟨hp, hn⟩
    exact ⟨⟨p - owner, (coordinateDistLE_iff_sub_mem_cube p owner).mp hp, by abel⟩, hn⟩

theorem positiveFamilyOwnerSources_card_le
    (hcanonical : ∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p)
    (R : ℕ) (x : FreeBinaryShift 4) (owner : Site 4) :
    (positiveFamilyOwnerSources F family R x owner).card ≤ actualCoarseChartBound 4 (R + 3) := by
  have hi := Finset.card_le_card_of_injOn (fun p => F.boxAt x p)
    (s := positiveFamilyOwnerSources F family R x owner)
    (t := nearbyAssignedBoxes F x (R + 3) owner) (by
      intro p hp
      exact nearbyAssignedBoxes_mem F x (R + 3) owner p
        ((mem_positiveFamilyOwnerSources F family R x owner p).mp hp).1) (by
      intro p hp q hq he
      have hp' := hcanonical x p ((mem_positiveFamilyOwnerSources F family R x owner p).mp hp).2
      have hq' := hcanonical x q ((mem_positiveFamilyOwnerSources F family R x owner q).mp hq).2
      exact hp'.symm.trans ((congrArg HalfOpenLatticeBox.lower he).trans hq'))
  exact hi.trans (nearbyAssignedBoxes_card_le F x (R + 3) owner)

theorem positiveFamilyOwnerSources_carrierCount_le
    (hcanonical : ∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p)
    (B : ℕ) (hcount : ∀ x p, (family x p).carrierCount ≤ B)
    (R : ℕ) (x : FreeBinaryShift 4) (owner : Site 4) :
    (∑ p ∈ positiveFamilyOwnerSources F family R x owner, (family x p).carrierCount) ≤
      actualCoarseChartBound 4 (R + 3) * B := by
  calc
    _ ≤ ∑ _p ∈ positiveFamilyOwnerSources F family R x owner, B :=
      Finset.sum_le_sum (fun p _ => hcount x p)
    _ = (positiveFamilyOwnerSources F family R x owner).card * B := by simp
    _ ≤ _ := Nat.mul_le_mul_right B (positiveFamilyOwnerSources_card_le F family hcanonical R x owner)

theorem positive_family_contributing_source
    {R : ℕ} (hwindow : window ≤ R * F.scale) {x : FreeBinaryShift 4}
    {owner p z : Site 4} (hz : z ∈ (family x p).positiveRegion.atAnchor p)
    (hzo : z ∈ (F.boxAt x owner).cells) :
    p ∈ positiveFamilyOwnerSources F family R x owner := by
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
  have hnear : CoordinateDistLE (R * F.scale) (p + w) p := by
    intro i
    have hb := (mem_latticeCube w).mp ((family x p).positiveRegion.bound w hw) i
    have hW : (window : ℤ) ≤ R * F.scale := by exact_mod_cast hwindow
    simpa only [Pi.add_apply, add_sub_cancel_left] using hb.trans hW
  have hpnear : CoordinateDistLE ((R + 3) * F.scale) p owner :=
    (hnear.symm.triangle (actual_coarse_site_near_reference F x owner hzo)).mono (by nlinarith)
  have hn : (family x p).packets.Nonempty := by
    obtain ⟨U, hU, _⟩ := Finset.mem_biUnion.mp hw
    exact ⟨U, hU⟩
  exact (mem_positiveFamilyOwnerSources F family R x owner p).mpr ⟨hpnear, hn⟩



theorem positiveFamilyOwnerUnion_covers_iff {R : ℕ} (hwindow : window ≤ R * F.scale)
    (x : FreeBinaryShift 4) (owner z : Site 4) (hzo : z ∈ (F.boxAt x owner).cells) :
    z ∈ positiveFamilyOwnerUnion F family R x owner ↔ ∃ p, z ∈ (family x p).positiveRegion.atAnchor p := by
  constructor
  · intro hz
    obtain ⟨p, _, hz⟩ := Finset.mem_biUnion.mp hz
    exact ⟨p, hz⟩
  · rintro ⟨p, hz⟩
    exact Finset.mem_biUnion.mpr ⟨p, positive_family_contributing_source F family hwindow hz hzo, hz⟩

/-- The finite physical owner complement is exactly the residual used by
the assembly API after translating the owner to its lower corner. -/
theorem positiveFamilyOwnerUnion_residualCells
    {R : ℕ} (hwindow : window ≤ R * F.scale)
    (prescribed : FreeBinaryShift 4 → Site 4 → Option (AnchoredBox P))
    (hnone : ∀ x u, prescribed x u = none ↔ ¬ ∃ p, u ∈ (family x p).positiveRegion.atAnchor p)
    (x : FreeBinaryShift 4) (owner : Site 4) :
    F.residualCells prescribed x owner =
      ((F.boxAt x owner).finsetCells \ positiveFamilyOwnerUnion F family R x owner).image
        (fun z => -(F.boxAt x owner).lower + z) := by
  unfold RegulatedFaceFamily.residualCells
  have he : (F.boxAt x owner).finsetCells.filter (fun z => prescribed x z = none) =
      (F.boxAt x owner).finsetCells \ positiveFamilyOwnerUnion F family R x owner := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hz, hp⟩
      exact ⟨hz, fun hu => (hnone x z).mp hp
        ((positiveFamilyOwnerUnion_covers_iff F family hwindow x owner z
          (((F.boxAt x owner).mem_finsetCells_iff z).mp hz)).mp hu)⟩
    · rintro ⟨hz, hp⟩
      exact ⟨hz, (hnone x z).mpr (fun hu => hp
        ((positiveFamilyOwnerUnion_covers_iff F family hwindow x owner z
          (((F.boxAt x owner).mem_finsetCells_iff z).mp hz)).mpr hu))⟩
  dsimp only
  rw [he]
  apply Finset.image_congr
  intro z _
  abel

end

end ContinuousRectangleTilings

end

/-!
# Literal directional residuals of selected protected families

The finite owner window is indexed by actual source anchors and actual
selected packets. Its uniform carrier count follows from regulated packing.
Complete source owner vectors, rather than independent charge fragments,
give the residual charge identity.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

section

variable {nearFactor gap A R window extent pitch clearance : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)





theorem positiveFamilyOwnerPacket_count_le
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hcanonical : ∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p)
    (B : ℕ) (hcount : ∀ x p, (family x p).carrierCount ≤ B)
    (x : FreeBinaryShift 4) (owner : Site 4) :
    (∑ r : PositiveFamilyOwnerPacketIndex F family (R := R) x owner,
      (positiveFamilyOwnerPacket F family hwindow hreal x owner r).packet.count) ≤
      actualCoarseChartBound 4 (R + 3) * B := by
  rw [Fintype.sum_sigma]
  change (∑ p : ↥(positiveFamilyOwnerSources F family R x owner),
    ∑ U : ↥(family x p.val).packets, U.val.geometry.count) ≤ _
  have hs : (∑ p : ↥(positiveFamilyOwnerSources F family R x owner),
      ∑ U : ↥(family x p.val).packets, U.val.geometry.count) =
      ∑ p ∈ positiveFamilyOwnerSources F family R x owner, (family x p).carrierCount := by
    trans ∑ p : ↥(positiveFamilyOwnerSources F family R x owner), (family x p.val).carrierCount
    · apply Finset.sum_congr rfl
      intro p _
      exact Finset.sum_coe_sort (family x p.val).packets (fun U => U.geometry.count)
    · exact Finset.sum_coe_sort (positiveFamilyOwnerSources F family R x owner)
        (fun p => (family x p).carrierCount)
  rw [hs]
  exact positiveFamilyOwnerSources_carrierCount_le F family hcanonical B hcount R x owner

theorem positiveFamilyOwnerPacket_union
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (x : FreeBinaryShift 4) (owner : Site 4) :
    (Finset.univ : Finset (PositiveFamilyOwnerPacketIndex F family (R := R) x owner)).biUnion
      (fun r => (positiveFamilyOwnerPacket F family hwindow hreal x owner r).region) =
        positiveFamilyOwnerUnion F family R x owner := by
  ext z
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and,
    positiveFamilyOwnerPacket, RelativeProtectedPacket.atAnchor_region,
    positiveFamilyOwnerUnion, RelativeProtectedPacketFamily.atAnchor_region]
  constructor
  · rintro ⟨⟨p, U⟩, hz⟩
    exact ⟨p.val, p.property, U.val, U.property, hz⟩
  · rintro ⟨p, hp, U, hU, hz⟩
    exact ⟨⟨⟨p, hp⟩, ⟨U, hU⟩⟩, hz⟩

theorem RelativeProtectedPacketFamily.atAnchor_disjoint
    (T : RelativeProtectedPacketFamily P movie window extent pitch clearance) (p : Site 4) :
    (↑T.packets : Set (RelativeProtectedPacket P movie window extent pitch clearance)).PairwiseDisjoint
      (fun U => U.positiveRegion.atAnchor p) := by
  intro U hU V hV hne
  apply Finset.disjoint_left.mpr
  intro z hzU hzV
  obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hzU
  obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp hzV
  have huv : u = v := add_left_cancel (heu.trans hev.symm)
  exact Finset.disjoint_left.mp (T.disjoint hU hV hne) hu (huv.symm ▸ hv)

theorem RelativeProtectedPacketFamily.atAnchor_vector
    (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (x : FreeBinaryShift 4) (p : Site 4) (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
      ∑ U ∈ T.packets, actualCarrierVector F x P (U.positiveRegion.atAnchor p) H := by
  rw [T.atAnchor_region]
  exact actualCarrierVector_biUnion F x P T.packets _ (T.atAnchor_disjoint p) H

theorem positiveFamilyOwnerPacket_vector
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (x : FreeBinaryShift 4) (owner : Site 4) :
    (∑ r : PositiveFamilyOwnerPacketIndex F family (R := R) x owner,
      actualCarrierVector F x P (positiveFamilyOwnerPacket F family hwindow hreal x owner r).region
        (F.boxAt x owner)) =
    ∑ p ∈ positiveFamilyOwnerSources F family R x owner,
      actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner) := by
  rw [Fintype.sum_sigma]
  simp only [positiveFamilyOwnerPacket, RelativeProtectedPacket.atAnchor_region]
  trans ∑ p : ↥(positiveFamilyOwnerSources F family R x owner),
      actualCarrierVector F x P ((family x p.val).positiveRegion.atAnchor p.val) (F.boxAt x owner)
  · apply Finset.sum_congr rfl
    intro p _
    exact (Finset.sum_coe_sort (family x p.val).packets
      (fun U => actualCarrierVector F x P (U.positiveRegion.atAnchor p.val) (F.boxAt x owner))).trans
      ((family x p.val).atAnchor_vector F x p.val (F.boxAt x owner)).symm
  · exact Finset.sum_coe_sort (positiveFamilyOwnerSources F family R x owner)
      (fun p => actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner))

theorem exists_directionalResidualCertificate_of_protected_family
    {M g0 B0 G B : ℕ}
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hcanonical : ∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p)
    (hcount : ∀ x p, (family x p).carrierCount ≤ B)
    (x : FreeBinaryShift 4) (owner : Site 4)
    (hadmissible : ∀ r ∈ activePacketOwnerFragments
        (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner,
      DirectionalHoleAdmissible (F.boxAt x owner)
        (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner r)
        movie M g0 B0 G (r.1.2.val.hole_kind r.2))
    (hsep : (activePacketOwnerFragments (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner :
        Set (PacketCarrierIndex (positiveFamilyOwnerPacket F family hwindow hreal x owner))).Pairwise
      (fun r s =>
        (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner r).SeparatedBy
        (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner s) (G : ℤ)))
    (hvector : (∑ p ∈ positiveFamilyOwnerSources F family R x owner,
      actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner)) =
        finiteRegionCharge P (F.boxAt x owner).finsetCells) :
    Nonempty (DirectionalResidualCertificate P M movie g0 (actualCoarseChartBound 4 (R + 3) * B) B0 G
      (F.boxAt x owner) ((F.boxAt x owner).finsetCells \ positiveFamilyOwnerUnion F family R x owner)) := by
  have hcert := exists_directionalResidualCertificate_of_actual_packets
    (positiveFamilyOwnerPacket F family hwindow hreal x owner) M movie g0
    (actualCoarseChartBound 4 (R + 3) * B) B0 G owner (fun r => r.1.2.val.hole_kind r.2)
    (positiveFamilyOwnerPacket_count_le F family hwindow hreal hcanonical B hcount x owner)
    hadmissible hsep ((positiveFamilyOwnerPacket_vector F family hwindow hreal x owner).trans hvector)
  rwa [positiveFamilyOwnerPacket_union F family hwindow hreal x owner] at hcert

end

end ContinuousRectangleTilings

end

/-!
# Medium separation for all actual selected owner holes

Different selected packets use the actual sparse private palettes. A
packet's retained internal guard handles its distinct carrier boxes.
The same proof covers packets at one source and at different sources.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem protected_family_owner_fragments_separated
    {nearFactor gap A R window extent colors pitch clearance guard : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hproper : ∀ x p U, U ∈ (family x p).packets → U.kind.IsProper)
    (hslots : ∀ x p U, U ∈ (family x p).packets → ∃ c < colors, U.slot = 3 * c + 1)
    (hindices : ∀ x p q U V, U ∈ (family x p).packets → V ∈ (family x q).packets →
      (p, U) ≠ (q, V) → CoordinateDistLE ((2 * (R + 1)) * F.scale) q p → U.slot ≠ V.slot)
    (hinternal : ∀ x p U, U ∈ (family x p).packets → guard ≤ U.internal_margin)
    (hfactor : 2 * A + 2 * (R + 1) ≤ nearFactor)
    (hclear : extent + guard ≤ clearance) (hguard : guard ≤ pitch)
    (hbudget : extent + guard + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap)
    (x : FreeBinaryShift 4) (owner : Site 4) :
    (activePacketOwnerFragments (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner :
        Set (PacketCarrierIndex (positiveFamilyOwnerPacket F family hwindow hreal x owner))).Pairwise
      (fun r s =>
        (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner r).SeparatedBy
        (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner s) (guard : ℤ)) := by
  let packet := positiveFamilyOwnerPacket F family hwindow hreal x owner
  have hactive (r : PacketCarrierIndex packet) (hr : r ∈ activePacketOwnerFragments packet owner) :
      ∃ z, z ∈ ((packet r.1).packet.box r.2).cells ∧ z ∈ (F.boxAt x owner).cells := by
    obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hr).2
    exact ⟨z, (mem_literalBoxIntersection _ _ z).mp
      (((packetOwnerFragment packet owner r).mem_finsetCells_iff z).mp hz)⟩
  intro r hr s hs hne
  rcases r with ⟨a, k⟩
  rcases s with ⟨b, l⟩
  apply HalfOpenLatticeBox.SeparatedBy.literal_intersections
  by_cases hab : a = b
  · subst b
    have hkl : k ≠ l := by
      intro he
      exact hne (by cases he; rfl)
    have hG : (guard : ℤ) ≤ a.2.val.internal_margin := by
      exact_mod_cast hinternal x a.1.val a.2.val a.2.property
    have hbase := (a.2.val.internal_separated hkl).weaken_gap hG
    exact hbase.translate a.1.val
  · obtain ⟨z, hzk, _⟩ := hactive ⟨a, k⟩ hr
    obtain ⟨w, hwl, _⟩ := hactive ⟨b, l⟩ hs
    obtain ⟨c, hc, hec⟩ := hslots x a.1.val a.2.val a.2.property
    obtain ⟨e, he, hee⟩ := hslots x b.1.val b.2.val b.2.property
    have hSk : CoreRodPalette ((packet a).packet.box k) (packet a).center (extent : ℤ) (pitch : ℤ)
        (clearance : ℤ) (3 * c + 1) a.2.val.kind := by
      rw [← hec]
      exact (packet a).packet.palette k
    have hTl : CoreRodPalette ((packet b).packet.box l) (packet b).center (extent : ℤ) (pitch : ℤ)
        (clearance : ℤ) (3 * e + 1) b.2.val.kind := by
      rw [← hee]
      exact (packet b).packet.palette l
    have hraw : (a.1.val, a.2.val) ≠ (b.1.val, b.2.val) := by
      intro heq
      have hp : a.1 = b.1 := Subtype.ext (congrArg Prod.fst heq)
      rcases a with ⟨pa, Ua⟩
      rcases b with ⟨pb, Ub⟩
      dsimp only at hp heq
      subst pb
      have hU : Ua = Ub := Subtype.ext (congrArg Prod.snd heq)
      subst Ub
      exact hab rfl
    exact actual_sparse_palette_separatedBy F x hSk hTl
      (fun i => lt_of_le_of_lt (hzk i).1 (hzk i).2)
      (fun i => lt_of_le_of_lt (hwl i).1 (hwl i).2)
      (hproper x b.1.val b.2.val b.2.property) hc he (packet a).levels (packet b).levels
      ((packet a).near k) ((packet b).near l)
      (fun hclose hce => hindices x a.1.val b.1.val a.2.val b.2.val a.2.property b.2.property hraw hclose
        (by rw [hec, hee, hce])) hfactor hclear hguard hbudget

end ContinuousRectangleTilings

end

/-!
# Continuous assembly from actual selected positive families

The hypotheses refer to the actual relative packet family: endpoint
incidence, sparse private indices, per-source count, literal directional
owner fragments, and the complete source vector. Finite owner windows,
medium hole separation, residual certificates, the prescribed positive
tiling, and continuity of the final tiling are conclusions of the proof.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem RegulatedFaceFamily.hasContinuousTiling_of_protected_family
    {nearFactor gap A R window extent colors pitch clearance M g0 B0 G L B : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hproper : ∀ x p U, U ∈ (family x p).packets → U.kind.IsProper)
    (hslots : ∀ x p U, U ∈ (family x p).packets → ∃ c < colors, U.slot = 3 * c + 1)
    (hindices : ∀ x p q U V, U ∈ (family x p).packets → V ∈ (family x q).packets →
      (p, U) ≠ (q, V) → CoordinateDistLE ((2 * (R + 1)) * F.scale) q p → U.slot ≠ V.slot)
    (hinternal : ∀ x p U, U ∈ (family x p).packets → G ≤ U.internal_margin)
    (hfactor : 2 * A + 2 * (R + 1) ≤ nearFactor)
    (hclear : extent + G ≤ clearance) (hguard : G ≤ pitch)
    (hbudget : extent + G + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap)
    (hcanonical : ∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p)
    (hcount : ∀ x p, (family x p).carrierCount ≤ B)
    (hl : ∀ p, IsLocallyConstant (fun x => family x p))
    (hs : ∀ g x p, family (shiftFree g x) (g + p) = family x p)
    (hadmissible : ∀ x owner, ∀ r ∈ activePacketOwnerFragments
        (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner,
      DirectionalHoleAdmissible (F.boxAt x owner)
        (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner r)
        movie M g0 B0 G (r.1.2.val.hole_kind r.2))
    (hvector : ∀ x owner, (∑ p ∈ positiveFamilyOwnerSources F family R x owner,
      actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner)) =
        finiteRegionCharge P (F.boxAt x owner).finsetCells)
    (filler : DirectionalFillerAt P M movie g0 (actualCoarseChartBound 4 (R + 3) * B) B0 G L)
    (hsize : L ≤ gap) : HasContinuousTiling P := by
  obtain ⟨prescribed, hclosure, hlocal, hshift, hnone⟩ :=
    exists_protected_family_overlay_assignment F family hwindow hreal hproper hslots
      (fun x p q U V hU hV hpq hnear => hindices x p q U V hU hV
        (fun he => hpq (congrArg Prod.fst he)) hnear)
      hfactor hclear hguard hbudget hl hs
  have certificates (x : FreeBinaryShift 4) (owner : Site 4) :
      DirectionalResidualCertificate P M movie g0 (actualCoarseChartBound 4 (R + 3) * B) B0 G
        ((F.boxAt x owner).translate (-(F.boxAt x owner).lower)) (F.residualCells prescribed x owner) := by
    have hsep := protected_family_owner_fragments_separated F family hwindow hreal hproper hslots
      hindices hinternal hfactor hclear hguard hbudget x owner
    let certificate := (exists_directionalResidualCertificate_of_protected_family F family
      hwindow hreal hcanonical hcount x owner (hadmissible x owner) hsep (hvector x owner)).some
    have ht := certificate.translate (-(F.boxAt x owner).lower)
    rw [positiveFamilyOwnerUnion_residualCells F family hwindow prescribed hnone x owner]
    exact ht
  exact F.hasContinuousTiling_of_directionalResidualCertificates prescribed hclosure
    (fun x u => (hlocal u).eventually_eq x) hshift certificates filler hsize

end ContinuousRectangleTilings

end

/-!
# The actual selected compact-core request field

The unique kind-zero descriptor at the owner of the class origin records
the selected whole class. This filter is finite, locally constant and
equivariant, and every actual selected class contributes its literal core.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical





















theorem chosenCompactCoreRequests_card_le
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale)
    (x : FreeBinaryShift 4) (anchor : Site 4) :
    (chosenCompactCoreRequests (reach := reach) F margin selected x anchor).card ≤
      volume R * incomingRunTransferLoadBound 4 A :=
  (Finset.card_filter_le _ _).trans (actualRunCandidateCodes_card_le F R margin A hscale hreach x anchor)







end ContinuousRectangleTilings

end

/-!
# Directional admissibility is determined by the actual finite chart

Every nonempty carrier-owner intersection has a site in the bounded
relative support. At that site the finite normalized chart records the
entire actual owner box. Thus all literal widths, designated kinds and
boundary gaps can be checked before coherent family selection.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

theorem literalBoxIntersection_translate {d : ℕ} (B C : HalfOpenLatticeBox d) (g : Site d) :
    (literalBoxIntersection B C).translate g = literalBoxIntersection (B.translate g) (C.translate g) := by
  apply HalfOpenLatticeBox.ext <;> funext i
  all_goals simp only [literalBoxIntersection, HalfOpenLatticeBox.translate, Pi.add_apply]; omega

namespace RelativeProtectedPacketFamily

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}





theorem chartDirectional_iff_physical
    (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    {nearFactor gap L M g0 B0 G : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (hwindow : window ≤ L) (x : FreeBinaryShift 4) (p : Site 4) :
    T.ChartDirectional (normalizedCoarseChartCode F L x p) M g0 B0 G ↔
      T.PhysicalDirectional F x p M g0 B0 G := by
  constructor
  · intro h U hU k owner hne
    obtain ⟨z, hzU, hzOwner⟩ := hne
    have hpz : p + (z - p) = z := by abel
    have hz : z - p ∈ (U.geometry.box k).cells :=
      ((U.geometry.box k).mem_translate_iff p (z - p)).mp (hpz.symm ▸ hzU)
    have hdelta : z - p ∈ latticeCube 4 L := by
      apply (mem_latticeCube _).mpr
      intro i
      have hb := (mem_latticeCube _).mp (U.bound k (z - p) hz) i
      have hw : (window : ℤ) ≤ L := by exact_mod_cast hwindow
      exact hb.trans hw
    let delta : ↥(latticeCube 4 L) := ⟨z - p, hdelta⟩
    have had := h U hU k delta hz
    have howner : decodeRelativeBox (normalizedCoarseChartCode F L x p delta) =
        (F.boxAt x owner).translate (-p) := by
      rw [normalizedCoarseChartCode_decodes]
      change (F.boxAt x (p + (z - p))).translate (-p) = _
      rw [hpz, F.boxAt_agrees_on_box x hzOwner]
    rw [howner] at had
    have ht := had.translate p
    rw [literalBoxIntersection_translate, HalfOpenLatticeBox.translate_add,
      add_neg_cancel, HalfOpenLatticeBox.translate_zero] at ht
    exact ht
  · intro h U hU k delta hz
    have had := h U hU k (p + delta.val) ⟨p + delta.val,
      ((U.geometry.box k).mem_translate_iff p delta.val).mpr hz,
      F.boxAt_contains x (p + delta.val)⟩
    have ht := had.translate (-p)
    rw [literalBoxIntersection_translate, HalfOpenLatticeBox.translate_add,
      neg_add_cancel, HalfOpenLatticeBox.translate_zero] at ht
    rw [normalizedCoarseChartCode_decodes]
    exact ht

theorem physicalDirectional_congr
    (T : RelativeProtectedPacketFamily P movie window extent pitch clearance)
    {nearFactor gap L M g0 B0 G : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (hwindow : window ≤ L) {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q) :
    T.PhysicalDirectional F x p M g0 B0 G ↔ T.PhysicalDirectional F y q M g0 B0 G := by
  rw [← T.chartDirectional_iff_physical F hwindow x p,
    ← T.chartDirectional_iff_physical F hwindow y q, he]

end RelativeProtectedPacketFamily

theorem exists_coherent_directional_protected_family_selection
    {nearFactor gap A window L extent pitch clearance M g0 B0 G : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4} {Key Y : Type*} [Finite Key]
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (key : FreeBinaryShift 4 → Site 4 → Key)
    (hlocal : ∀ p, IsLocallyConstant (fun x => key x p))
    (hshift : ∀ g x p, key (shiftFree g x) (g + p) = key x p)
    (family : Y → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (Allowed : Key → Y → Prop)
    (target : Key → HalfOpenLatticeBox 4 → RectangleChargeRing P)
    (hwindow : window ≤ L) (hA : A * F.scale ≤ L)
    (hexists : ∀ x p, ∃ certificate : Y,
      Allowed (key x p) certificate ∧
      (∀ center ∈ (family certificate).centers, ∀ i,
        p i + center i ∈ actualEndpointLevels F x A p i) ∧
      (family certificate).PhysicalDirectional F x p M g0 B0 G ∧
      ∀ D, (family certificate).positiveRegion.normalizedVector F x p D = target (key x p) D) :
    ∃ selected : FreeBinaryShift 4 → Site 4 → Y,
      (∀ x p, Allowed (key x p) (selected x p) ∧
        (∀ center ∈ (family (selected x p)).centers, ∀ i,
          p i + center i ∈ actualEndpointLevels F x A p i) ∧
        (family (selected x p)).PhysicalDirectional F x p M g0 B0 G ∧
        ∀ D, (family (selected x p)).positiveRegion.normalizedVector F x p D = target (key x p) D) ∧
      (∀ p, IsLocallyConstant (fun x => selected x p)) ∧
      (∀ g x p, selected (shiftFree g x) (g + p) = selected x p) ∧
      ∃ catalogue : Finset Y, ∀ x p, selected x p ∈ catalogue := by
  let jointKey := fun x p => (normalizedCoarseChartCode F L x p, key x p)
  have hJointLocal (p : Site 4) : IsLocallyConstant (fun x => jointKey x p) :=
    (normalizedCoarseChartCode_isLocallyConstant F L p).prodMk (hlocal p)
  have hJointShift (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) :
      jointKey (shiftFree g x) (g + p) = jointKey x p := by
    simp only [jointKey, normalizedCoarseChartCode_translate, hshift]
  let Valid := fun x p certificate => Allowed (key x p) certificate ∧
    (∀ center ∈ (family certificate).centers, ∀ i,
      p i + center i ∈ actualEndpointLevels F x A p i) ∧
    (family certificate).PhysicalDirectional F x p M g0 B0 G ∧
    ∀ D, (family certificate).positiveRegion.normalizedVector F x p D = target (key x p) D
  apply exists_coherent_finite_key_selection jointKey hJointLocal hJointShift Valid hexists
  intro x p y q he certificate
  have hc := congrArg Prod.fst he
  have hk := congrArg Prod.snd he
  change normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q at hc
  change key x p = key y q at hk
  dsimp only [Valid]
  rw [hk]
  apply and_congr Iff.rfl
  apply and_congr
  · apply forall_congr'
    intro center
    apply imp_congr_right
    intro _
    exact forall_congr' (fun i => actual_normalized_endpoint_membership_congr F hc hA center i)
  · apply and_congr
    · exact (family certificate).physicalDirectional_congr F hwindow hc
    · exact forall_congr' (fun D => by
        rw [(family certificate).positiveRegion.normalizedVector_congr F hc hwindow D])

theorem physicalDirectional_owner_packet_fragments
    {nearFactor gap A R window extent pitch clearance M g0 B0 G : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hphysical : ∀ x p, (family x p).PhysicalDirectional F x p M g0 B0 G)
    (x : FreeBinaryShift 4) (owner : Site 4)
    (r : PacketCarrierIndex (positiveFamilyOwnerPacket F family hwindow hreal x owner))
    (hr : r ∈ activePacketOwnerFragments (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner) :
    DirectionalHoleAdmissible (F.boxAt x owner)
      (packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner r)
      movie M g0 B0 G (r.1.2.val.hole_kind r.2) := by
  obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hr).2
  have hz' := (mem_literalBoxIntersection _ _ z).mp
    (((packetOwnerFragment (positiveFamilyOwnerPacket F family hwindow hreal x owner) owner r).mem_finsetCells_iff z).mp hz)
  exact hphysical x r.1.1.val r.1.2.val r.1.2.property r.2 owner ⟨z, hz'⟩

end ContinuousRectangleTilings

end

/-!
# The exact all-phase macrocurrent of the coherently selected classes

Actual labels force a `some` output of the whole-class selector. Relative
phase and numerical joint ranks identify its literal family uniquely.
The full signed macrocurrent therefore uses exactly those selected cores
and selected rods, without an independent template-choice premise.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical





theorem selected_actual_class_core_run_vector
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hP : TwoAxisCondition P) (hM : ∀ C ∈ P, ∀ i : Fin 4, (C i : ℕ) ∣ M)
    (x : FreeBinaryShift 4) (phase : Offset R) (source : Site 4)
    (label : ActualOwnerJointLabel F x R phase reach margin source) (H : HalfOpenLatticeBox 4) :
    let data := selectedActualClassData F margin hexcl selected hvalid x phase source label
    actualCarrierVector F x P (runGeometryCells
      (runGeometryBox (source + data.family.origin) data.template.core)) H +
      (∑ i : Fin 4, actualCarrierVector F x P (runGeometryCells ((data.template.rod i).translate source)) H) =
    actualCarrierVector F x P (runGeometryCells
      (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.assembledBox) H := by
  let data := selectedActualClassData F margin hexcl selected hvalid x phase source label
  have hs := (actual_label_has_selected_whole_class F margin hexcl selected hvalid x phase source label).choose_spec
  have hfamily : (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family =
      data.family.translate source := hs.2.2.2.2
  obtain ⟨template, hcore, _, hrod⟩ := data.template.exists_of_eq_translate hfamily
  have hv := congrFun (actual_carrier_vector_core_add_rods F x R phase reach margin (hexcl x phase)
    source label hmesh hreach template hP hM) H
  have horigin : (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.origin =
      source + data.family.origin := congrArg AlignedAnchorClass.origin hfamily
  rw [horigin, hcore] at hv
  simp_rw [hrod] at hv
  exact hv.symm

theorem signed_tagged_selected_actual_core_run_current
    {nearFactor gap meshBound reach margin M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (palette P : Finset (Box 4)) (a b : ℕ+) (c : Box 4 → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (hmesh : ∀ tag : MacroCoefficientCopy palette c, ∀ i, (tag.box a b i : ℕ) ≤ meshBound)
    (hscale : meshBound ≤ F.scale) (hreach : 2 * meshBound ≤ reach)
    (hexcl : ∀ (x : FreeBinaryShift 4) (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)),
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin))
    (selected : ∀ tag : MacroCoefficientCopy palette c, WholeClassSelectorFamily P (tag.box a b) M base h0 A window N)
    (hvalid : ∀ tag phase rank x p,
      WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase) phase rank x p
        (selected tag phase rank x p))
    (hP : TwoAxisCondition P) (hM : ∀ C ∈ P, ∀ i : Fin 4, (C i : ℕ) ∣ M) (reference : Site 4) :
    (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
      ∑ D ∈ nearbyAssignedBoxes F x 5 reference,
        ∑ q : LocalClassIndex F x (tag.box a b) phase reach margin D.lower,
          let data := selectedActualClassData F margin (fun x phase => hexcl x tag phase)
            (selected tag) (hvalid tag) x phase D.lower q
          tag.sign •
            (actualCarrierVector F x P (runGeometryCells
              (runGeometryBox (D.lower + data.family.origin) data.template.core)) (F.boxAt x reference) +
              ∑ i : Fin 4, actualCarrierVector F x P
                (runGeometryCells ((data.template.rod i).translate D.lower)) (F.boxAt x reference))) =
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  have hreplace (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b))
      (source : Site 4) (q : LocalClassIndex F x (tag.box a b) phase reach margin source) :=
    selected_actual_class_core_run_vector F margin (fun x phase => hexcl x tag phase)
      (selected tag) (hvalid tag) (hmesh tag) hreach hP hM x phase source q (F.boxAt x reference)
  simp_rw [hreplace]
  exact signed_tagged_actual_family_current F x palette P a b c hweights hmesh hscale (hexcl x) reference

end ContinuousRectangleTilings

end

/-!
# Exact finite incoming class catalogues and compact request reindexing

Real incoming source boxes, actual phases and actual joint labels embed
without repetitions into the canonical selected class type. The compact
request equivalence reindexes their entire finite vector sum exactly.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (reference : Site 4)





theorem incomingSelectedClass_injective :
    Function.Injective (incomingSelectedClass F margin hexcl selected hvalid x reference) := by
  rintro ⟨phase, D, label⟩ ⟨phase', E, label'⟩ he
  have hsrc := congrArg (fun c : SelectedWholeClassIndex F selected x => c.val.1) he
  have hphase := congrArg (fun c : SelectedWholeClassIndex F selected x => c.val.2.1) he
  have hrank := congrArg (fun c : SelectedWholeClassIndex F selected x => c.val.2.2) he
  change D.val.lower = E.val.lower at hsrc
  have hD : D = E := by
    apply Subtype.ext
    have hd := nearbyAssignedBoxes_lower_reference F x 5 reference D.property
    have he := nearbyAssignedBoxes_lower_reference F x 5 reference E.property
    exact hd.symm.trans ((congrArg (F.boxAt x) hsrc).trans he)
  subst E
  change relativeRunPhase R phase D.val.lower = relativeRunPhase R phase' D.val.lower at hphase
  have hp : phase = phase' := relativeRunPhase_injective R D.val.lower hphase
  subst phase'
  change jointLabelRankCode label.val = jointLabelRankCode label'.val at hrank
  have hl : label = label' := Subtype.ext (jointLabelRankCode_injective hrank)
  subst label'
  rfl



theorem mem_incomingSelectedClassCatalogue_source
    {cls : SelectedWholeClassIndex F selected x}
    (hc : cls ∈ incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference) :
    F.boxAt x cls.val.1 ∈ nearbyAssignedBoxes F x 5 reference := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hc
  change F.boxAt x r.2.1.val.lower ∈ _
  rw [nearbyAssignedBoxes_lower_reference F x 5 reference r.2.1.property]
  exact r.2.1.property

theorem sum_incomingSelectedClassCatalogue {G : Type*} [AddCommMonoid G]
    (f : SelectedWholeClassIndex F selected x → G) :
    (∑ cls ∈ incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference, f cls) =
      ∑ r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference,
        f (incomingSelectedClass F margin hexcl selected hvalid x reference r) := by
  unfold incomingSelectedClassCatalogue
  rw [Finset.sum_image (fun r _ s _ he => incomingSelectedClass_injective F margin hexcl selected hvalid x reference he)]



theorem sum_incomingCompactRequestCatalogue {G : Type*} [AddCommMonoid G] {meshBound : ℕ}
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (f : SelectedWholeClassIndex F selected x → G) :
    (∑ r ∈ incomingCompactRequestCatalogue F margin hexcl selected hvalid x reference hmesh hreach hscale,
      f (compactRequestSelectedClass (reach := reach) F margin selected x r)) =
      ∑ r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference,
        f (incomingSelectedClass F margin hexcl selected hvalid x reference r) := by
  unfold incomingCompactRequestCatalogue
  rw [Finset.sum_map]
  have he (cls : SelectedWholeClassIndex F selected x) :
      compactRequestSelectedClass (reach := reach) F margin selected x
        ((compactRequestEquivSelectedClass F margin selected x hexcl hmesh hreach hscale hvalid).symm cls) = cls :=
    (compactRequestEquivSelectedClass F margin selected x hexcl hmesh hreach hscale hvalid).apply_symm_apply cls
  simp only [Equiv.toEmbedding_apply, he]
  exact sum_incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference f

end

end ContinuousRectangleTilings

end

/-!
# Merge actual private compact component families

Distinct component request slots and actual endpoint separation prove all
cross-family disjointness at the common owner anchor. The resulting family
retains the exact sum of the component owner vectors and carrier counts.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem disjoint_site_translate_image {d : ℕ} {U V : Finset (Site d)} (hd : Disjoint U V) (p : Site d) :
    Disjoint (U.image (fun z => p + z)) (V.image (fun z => p + z)) := by
  apply Finset.disjoint_left.mpr
  intro z hzU hzV
  obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hzU
  obtain ⟨v, hv, hev⟩ := Finset.mem_image.mp hzV
  have huv : u = v := add_left_cancel (heu.trans hev.symm)
  exact Finset.disjoint_left.mp hd hu (huv.symm ▸ hv)

theorem RelativeProtectedPacket.disjoint_relative_region_of_actual_slots
    {nearFactor gap A R window extent slots pitch clearance : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
    (U V : RelativeProtectedPacket P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hU : ∀ i, p i + U.center i ∈ actualEndpointLevels F x A p i)
    (hV : ∀ i, p i + V.center i ∈ actualEndpointLevels F x A p i)
    (hproper : V.kind.IsProper) (hsU : U.slot < slots) (hsV : V.slot < slots) (hslots : U.slot ≠ V.slot)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap) :
    Disjoint U.positiveRegion.region V.positiveRegion.region := by
  have hd := (U.atAnchor F x p hwindow hU).disjoint_region (V.atAnchor F x p hwindow hV)
    hproper hsU hsV (fun _ => hslots) hfactor hclear hbudget
  rw [U.atAnchor_region, V.atAnchor_region] at hd
  apply Finset.disjoint_left.mpr
  intro z hzU hzV
  exact Finset.disjoint_left.mp hd (Finset.mem_image.mpr ⟨z, hzU, rfl⟩)
    (Finset.mem_image.mpr ⟨z, hzV, rfl⟩)

namespace RelativeProtectedPacketFamily

section

variable {P : Finset (Box 4)} {movie : Fin 4} {window extent pitch clearance : ℕ}
    {ι : Type*} (S : Finset ι)
    (family : ι → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hcross : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ U ∈ (family j).packets, ∀ V ∈ (family k).packets,
      Disjoint U.positiveRegion.region V.positiveRegion.region)



theorem merge_region :
    (merge S family hcross).positiveRegion.region = S.biUnion (fun j => (family j).positiveRegion.region) := by
  ext z
  change z ∈ (S.biUnion (fun j => (family j).packets)).biUnion (fun U => U.positiveRegion.region) ↔
    z ∈ S.biUnion (fun j => (family j).packets.biUnion (fun U => U.positiveRegion.region))
  simp only [Finset.mem_biUnion]
  constructor
  · rintro ⟨U, ⟨j, hj, hU⟩, hz⟩
    exact ⟨j, hj, U, hU, hz⟩
  · rintro ⟨j, hj, U, hU, hz⟩
    exact ⟨U, ⟨j, hj, hU⟩, hz⟩

theorem merge_atAnchor (p : Site 4) :
    (merge S family hcross).positiveRegion.atAnchor p = S.biUnion (fun j => (family j).positiveRegion.atAnchor p) := by
  change ((merge S family hcross).positiveRegion.region).image (fun z => p + z) = _
  rw [merge_region, Finset.biUnion_image]
  rfl

theorem merge_carrierCount
    (hsets : (↑S : Set ι).PairwiseDisjoint (fun j => (family j).packets)) :
    (merge S family hcross).carrierCount = ∑ j ∈ S, (family j).carrierCount := by
  unfold carrierCount merge
  rw [Finset.sum_biUnion hsets]

theorem merge_vector {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (x : FreeBinaryShift 4) (p : Site 4) (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P ((merge S family hcross).positiveRegion.atAnchor p) H =
      ∑ j ∈ S, actualCarrierVector F x P ((family j).positiveRegion.atAnchor p) H := by
  rw [merge_atAnchor]
  apply actualCarrierVector_biUnion F x P S
  intro j hj k hk hne
  apply disjoint_site_translate_image
  apply Finset.disjoint_left.mpr
  intro z hzJ hzK
  obtain ⟨U, hU, hzU⟩ := Finset.mem_biUnion.mp hzJ
  obtain ⟨V, hV, hzV⟩ := Finset.mem_biUnion.mp hzK
  exact Finset.disjoint_left.mp (hcross j hj k hk hne U hU V hV) hzU hzV

theorem merge_physicalDirectional {nearFactor gap M g0 B0 G : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
    (hd : ∀ j ∈ S, (family j).PhysicalDirectional F x p M g0 B0 G) :
    (merge S family hcross).PhysicalDirectional F x p M g0 B0 G := by
  intro U hU k owner hne
  obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
  exact hd j hj U hU k owner hne

end

end RelativeProtectedPacketFamily

theorem exists_actual_merged_protected_family
    {nearFactor gap A R window extent slots pitch clearance M g0 B0 G count perComponent : ℕ}
    {P : Finset (Box 4)} {movie : Fin 4} {ι : Type*}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
    (S : Finset ι) (family : ι → RelativeProtectedPacketFamily P movie window extent pitch clearance)
    (hwindow : window ≤ R * F.scale)
    (hreal : ∀ j ∈ S, ∀ center ∈ (family j).centers, ∀ i,
      p i + center i ∈ actualEndpointLevels F x A p i)
    (hmeta : ∀ j ∈ S, ∀ U ∈ (family j).packets, U.kind.IsProper ∧ U.slot < slots ∧ U.internal_margin = G)
    (hslotCross : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ U ∈ (family j).packets, ∀ V ∈ (family k).packets,
      U.slot ≠ V.slot)
    (hslotLocal : ∀ j ∈ S, ∀ U ∈ (family j).packets, ∀ V ∈ (family j).packets, U.slot = V.slot → U = V)
    (hfactor : 2 * A + 2 * R ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius slots pitch clearance ≤ gap)
    (hcount : S.card ≤ count) (hsize : ∀ j ∈ S, (family j).carrierCount ≤ perComponent)
    (hdirectional : ∀ j ∈ S, (family j).PhysicalDirectional F x p M g0 B0 G) :
    ∃ T : RelativeProtectedPacketFamily P movie window extent pitch clearance,
      T.carrierCount ≤ count * perComponent ∧
      (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x A p i) ∧
      (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < slots ∧ U.internal_margin = G) ∧
      (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
      (∀ U ∈ T.packets, ∃ j ∈ S, U ∈ (family j).packets) ∧
      T.PhysicalDirectional F x p M g0 B0 G ∧
      ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
        ∑ j ∈ S, actualCarrierVector F x P ((family j).positiveRegion.atAnchor p) H := by
  have hcross : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ U ∈ (family j).packets, ∀ V ∈ (family k).packets,
      Disjoint U.positiveRegion.region V.positiveRegion.region := by
    intro j hj k hk hne U hU V hV
    exact U.disjoint_relative_region_of_actual_slots F x p V hwindow
      (hreal j hj U.center ((family j).center_mem hU))
      (hreal k hk V.center ((family k).center_mem hV))
      (hmeta k hk V hV).1 (hmeta j hj U hU).2.1 (hmeta k hk V hV).2.1
      (hslotCross j hj k hk hne U hU V hV) hfactor hclear hbudget
  have hsets : (↑S : Set ι).PairwiseDisjoint (fun j => (family j).packets) := by
    intro j hj k hk hne
    exact Finset.disjoint_left.mpr (fun U hU hV => hslotCross j hj k hk hne U hU U hV rfl)
  let T := RelativeProtectedPacketFamily.merge S family hcross
  refine ⟨T, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [RelativeProtectedPacketFamily.merge_carrierCount S family hcross hsets]
    calc
      _ ≤ ∑ _j ∈ S, perComponent := Finset.sum_le_sum hsize
      _ = S.card * perComponent := by simp
      _ ≤ _ := Nat.mul_le_mul_right perComponent hcount
  · intro center hc i
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
    exact hreal j hj U.center ((family j).center_mem hU) i
  · intro U hU
    obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
    exact hmeta j hj U hU
  · intro U hU V hV he
    obtain ⟨j, hj, hU⟩ := Finset.mem_biUnion.mp hU
    obtain ⟨k, hk, hV⟩ := Finset.mem_biUnion.mp hV
    by_cases hjk : j = k
    · subst k
      exact hslotLocal j hj U hU V hV he
    · exact False.elim (hslotCross j hj k hk hjk U hU V hV he)
  · intro U hU
    exact Finset.mem_biUnion.mp hU
  · exact RelativeProtectedPacketFamily.merge_physicalDirectional S family hcross F x p hdirectional
  · exact RelativeProtectedPacketFamily.merge_vector S family hcross F x p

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
# Exact signed current of the selected original run requests

Positive packet targets use the signed projected route weight. Summing
the literal face-owner vectors gives precisely the signed complete run
vector, including at owners outside the route. Zero edges may be discarded.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem integerCopySign_smul_eq_signedRunTransfer {A : Type*} [AddCommGroup A] (z : ℤ) (v : A) :
    integerCopySign z • v = signedRunTransfer (decide (z < 0)) v := by
  by_cases hz : z < 0 <;> simp [integerCopySign, signedRunTransfer, hz]

theorem faceOwnerCharge_neg {P : Finset (Box 4)} (D E H : HalfOpenLatticeBox 4) (c : RectangleChargeRing P) :
    faceOwnerCharge D E H (-c) = -faceOwnerCharge D E H c := by
  unfold faceOwnerCharge
  split <;> split <;> simp_all

theorem WholeClassRunTuple.full_actual_signed_edge_vector
    {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N) (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (hMpos : 0 < M) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (negative : Bool) (H : HalfOpenLatticeBox 4) :
    let B := (data.route i hi).region.translate source
    let routing := (data.route i hi).routing F x source (hreal.2 i hi)
    let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) (B.lower i)
      (M * data.template.tails i) (dvd_mul_right M _)
    (∑ e : Fin (data.route i hi).count × Fin (data.route i hi).count,
      faceOwnerCharge (((data.route i hi).owner e.2).translate source)
        (((data.route i hi).owner e.1).translate source) H (Φ (signedRunTransfer negative (routing.weight e.1 e.2)))) =
      signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells B) H) := by
  let B := (data.route i hi).region.translate source
  let routing := (data.route i hi).routing F x source (hreal.2 i hi)
  let Φ := projectedRunChargeMap P i M (fun C hC => hM C hC i) (B.lower i)
    (M * data.template.tails i) (dvd_mul_right M _)
  have hv := data.full_actual_edge_vector F margin hexcl hmesh hreach x source hreal hMpos hM i hi H
  have hsum : (∑ e : Fin (data.route i hi).count × Fin (data.route i hi).count,
      ((if H = (((data.route i hi).owner e.2).translate source) then Φ (routing.weight e.1 e.2) else 0) -
       (if H = (((data.route i hi).owner e.1).translate source) then Φ (routing.weight e.1 e.2) else 0))) =
    ∑ e : Fin (data.route i hi).count × Fin (data.route i hi).count,
      faceOwnerCharge (((data.route i hi).owner e.2).translate source)
        (((data.route i hi).owner e.1).translate source) H (Φ (routing.weight e.1 e.2)) := by
    apply Finset.sum_congr rfl
    intro e _
    unfold faceOwnerCharge
    split_ifs <;> abel
  have hv' := hv.trans hsum
  cases negative
  · exact hv'.symm
  · change (∑ e : Fin (data.route i hi).count × Fin (data.route i hi).count,
      faceOwnerCharge (((data.route i hi).owner e.2).translate source)
        (((data.route i hi).owner e.1).translate source) H (Φ (-(routing.weight e.1 e.2)))) = _
    simp only [map_neg, faceOwnerCharge_neg, Finset.sum_neg_distrib]
    exact congrArg Neg.neg hv'.symm



end ContinuousRectangleTilings

end

/-!
# Exact finite incoming selected-edge catalogues

The actual finite source/class catalogue and the selected route's genuine
finite owner indices enumerate the nonzero directed edges without repeats.
The active-request equivalence reindexes their entire vector sum exactly.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical









section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (reference : Site 4)





theorem incomingSelectedRunEdge_injective :
    Function.Injective (incomingSelectedRunEdge F margin hexcl selected hvalid x reference) := by
  intro r s he
  have hclass : incomingSelectedClass F margin hexcl selected hvalid x reference r.1 =
      incomingSelectedClass F margin hexcl selected hvalid x reference s.1 := by
    apply Subtype.ext
    exact Prod.ext (congrArg SelectedNonzeroRunEdgeIndex.source he)
      (Prod.ext (congrArg SelectedNonzeroRunEdgeIndex.phase he) (congrArg SelectedNonzeroRunEdgeIndex.rank he))
  have hcls := incomingSelectedClass_injective F margin hexcl selected hvalid x reference hclass
  rcases r with ⟨cls, e⟩
  rcases s with ⟨cls', e'⟩
  have hc : cls = cls' := hcls
  subst cls'
  have hee : e = e' := by
    apply Subtype.ext
    apply chosenDirectedEdgeDescriptor_injective _ cls.2.1.val.lower
    exact congrArg (fun t : SelectedNonzeroRunEdgeIndex F selected x =>
      chosenDirectedEdgeDescriptor t.data t.source t.edge) he
  subst e'
  rfl



theorem sum_incomingSelectedRunEdgeCatalogue {G : Type*} [AddCommMonoid G]
    (f : SelectedNonzeroRunEdgeIndex F selected x → G) :
    (∑ e ∈ incomingSelectedRunEdgeCatalogue F margin hexcl selected hvalid x reference, f e) =
      ∑ r : IncomingSelectedRunEdgeIndex F margin hexcl selected hvalid x reference,
        f (incomingSelectedRunEdge F margin hexcl selected hvalid x reference r) := by
  unfold incomingSelectedRunEdgeCatalogue
  rw [Finset.sum_image (fun r _ s _ he => incomingSelectedRunEdge_injective F margin hexcl selected hvalid x reference he)]



theorem sum_incomingOriginalRunRequestCatalogue {G : Type*} [AddCommMonoid G] {meshBound : ℕ}
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (f : SelectedNonzeroRunEdgeIndex F selected x → G) :
    (∑ r ∈ incomingOriginalRunRequestCatalogue F margin hexcl selected hvalid x reference hmesh hreach hscale,
      f (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r)) =
      ∑ r : IncomingSelectedRunEdgeIndex F margin hexcl selected hvalid x reference,
        f (incomingSelectedRunEdge F margin hexcl selected hvalid x reference r) := by
  unfold incomingOriginalRunRequestCatalogue
  rw [Finset.sum_map]
  simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply]
  exact sum_incomingSelectedRunEdgeCatalogue F margin hexcl selected hvalid x reference f

end

end ContinuousRectangleTilings

end

/-!
# Finite local codes retaining actual selected whole-class tuples

Only finitely many descriptor lookups occur in a fixed candidate catalogue.
Their selected values lie in a finite union of the selector's finite ranges.
Recording those values in the source key proves exact tuple readback without
assuming that every local selector factors through the coarse chart alone.
The catalogue is used for selection after scale, never for packet bounds.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (selected : WholeClassSelectorFamily P R M base h0 A window N)



theorem wholeClassLookupValue_isLocallyConstant
    (hlocal : ∀ phase rank p, IsLocallyConstant (fun x => selected phase rank x p)) (p : Site 4) (code : ℕ) :
    IsLocallyConstant (fun x => wholeClassLookupValue selected x p code) := by
  cases hc : decodeRunCandidateCoordinates R code with
  | none => simp only [wholeClassLookupValue, hc]; exact IsLocallyConstant.const none
  | some c => simpa only [wholeClassLookupValue, hc] using hlocal c.sourcePhase c.rank (p + c.source.lower)

theorem wholeClassLookupValue_translate
    (hshift : ∀ phase rank g x p, selected phase rank (shiftFree g x) (g + p) = selected phase rank x p)
    (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) (code : ℕ) :
    wholeClassLookupValue selected (shiftFree g x) (g + p) code = wholeClassLookupValue selected x p code := by
  cases hc : decodeRunCandidateCoordinates R code with
  | none => simp only [wholeClassLookupValue, hc]
  | some c =>
    simp only [wholeClassLookupValue, hc]
    rw [show g + p + c.source.lower = g + (p + c.source.lower) by abel, hshift]

theorem exists_wholeClassLookupCatalogue
    (hcatalogue : ∀ phase rank, ∃ S : Finset (Option (WholeClassRunTuple P R M base h0 A window N)),
      ∀ x p, selected phase rank x p ∈ S) (codes : Finset ℕ) :
    ∃ catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)),
      none ∈ catalogue ∧ ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue := by
  have hex (code : ↥codes) : ∃ S : Finset (Option (WholeClassRunTuple P R M base h0 A window N)),
      ∀ x p, wholeClassLookupValue selected x p code.val ∈ S := by
    cases hc : decodeRunCandidateCoordinates R code.val with
    | none => exact ⟨{none}, by intro x p; simp only [wholeClassLookupValue, hc, Finset.mem_singleton]⟩
    | some c =>
      obtain ⟨S, hS⟩ := hcatalogue c.sourcePhase c.rank
      refine ⟨S, ?_⟩
      intro x p
      simpa only [wholeClassLookupValue, hc] using hS x (p + c.source.lower)
  choose S hS using hex
  refine ⟨insert none (Finset.univ.biUnion S), Finset.mem_insert_self _ _, ?_⟩
  intro x p code hc
  exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨code, hc⟩, Finset.mem_univ _, hS ⟨code, hc⟩ x p⟩)





theorem wholeClassLookupCode_isLocallyConstant (codes : Finset ℕ)
    (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    (hlocal : ∀ phase rank p, IsLocallyConstant (fun x => selected phase rank x p)) (p : Site 4) :
    IsLocallyConstant (fun x => wholeClassLookupCode selected codes catalogue hbound x p) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hf (code : ↥codes) : ∀ᶠ y in 𝓝 x,
      wholeClassLookupValue selected y p code.val = wholeClassLookupValue selected x p code.val :=
    (wholeClassLookupValue_isLocallyConstant selected hlocal p code.val).eventually_eq x
  filter_upwards [Filter.eventually_all.mpr hf] with y hy
  funext code
  exact Subtype.ext (hy code)

theorem wholeClassLookupCode_translate (codes : Finset ℕ)
    (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    (hshift : ∀ phase rank g x p, selected phase rank (shiftFree g x) (g + p) = selected phase rank x p)
    (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) :
    wholeClassLookupCode selected codes catalogue hbound (shiftFree g x) (g + p) =
      wholeClassLookupCode selected codes catalogue hbound x p := by
  funext code
  exact Subtype.ext (wholeClassLookupValue_translate selected hshift g x p code.val)

theorem wholeClassLookupCode_readback (codes : Finset ℕ)
    (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (code : ℕ) (hc : code ∈ codes) {c : RunCandidateCoordinates R}
    (hdecode : decodeRunCandidateCoordinates R code = some c) :
    selected c.sourcePhase c.rank x (p + c.source.lower) = selected c.sourcePhase c.rank y (q + c.source.lower) := by
  have hh := congrArg Subtype.val (congrFun he ⟨code, hc⟩)
  simpa only [wholeClassLookupCode, wholeClassLookupValue, hdecode] using hh

end

theorem actualWholeClassSelectorFamily_finite_ranges
    {nearFactor gap meshBound reach M base h0 A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (P : Finset (Box 4)) (R : Box 4) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (h0pos : 0 < h0) (hMpos : 0 < M) (hminmesh : ∀ j, h0 ≤ (R j : ℕ))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hmeshBase : 2 * meshBound ≤ base) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (hreachScale : reach ≤ A * F.scale)
    (hP : TwoAxisCondition P) (original : ↥P)
    (hAR : ∀ j, (original.val j : ℤ) ∣ (R j : ℤ)) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) :
    let selected := actualWholeClassSelectorFamily F P R margin hexcl h0pos hMpos hminmesh hmesh hmeshBase hreach
      hscale hreachScale hP original hAR hM
    ∀ phase rank, ∃ catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A
      (reach + 5 * F.scale) (actualCoarseChartBound 4 (4 + A)))), ∀ x p, selected phase rank x p ∈ catalogue := by
  dsimp only
  intro phase rank
  exact (exists_actual_coherent_whole_class_selection F P R margin hexcl h0pos hMpos hminmesh hmesh hmeshBase hreach
    hscale hreachScale hP original hAR hM phase rank).choose_spec.2.2.2

end ContinuousRectangleTilings

end

/-!
# Actual source request fields agree under the complete finite key

The actual coarse chart determines the candidate labels. The retained
whole-class lookup values determine compact-core and nonzero-edge tests.
Their conjunction therefore transports both actual request fields exactly.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (codes : Finset ℕ)
    (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)

theorem wholeClassLookupCode_active_test_congr {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (code : ℕ) (hc : code ∈ codes) :
    chosenActiveRunTest selected x p code = chosenActiveRunTest selected y q code := by
  cases hd : decodeRunCandidateCoordinates R code with
  | none => simp only [chosenActiveRunTest, hd]
  | some c =>
    have hv := wholeClassLookupCode_readback selected codes catalogue hbound he code hc hd
    simp only [chosenActiveRunTest, hd, hv]

theorem wholeClassLookupCode_compact_test_congr {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (code : ℕ) (hc : code ∈ codes) :
    chosenCompactCoreTest selected x p code = chosenCompactCoreTest selected y q code := by
  cases hd : decodeRunCandidateCoordinates R code with
  | none => simp only [chosenCompactCoreTest, hd]
  | some c =>
    have hv := wholeClassLookupCode_readback selected codes catalogue hbound he code hc hd
    simp only [chosenCompactCoreTest, hd, hv]

theorem actual_selected_request_fields_congr
    {nearFactor gap reach L : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hL : reach + 12 * F.scale ≤ L)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hcandidate : ∀ x p, actualRunCandidateCodes F R reach margin x p ⊆ codes)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (hcoarse : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (hlookup : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q) :
    chosenActiveRunRequests (reach := reach) F margin selected y q = chosenActiveRunRequests (reach := reach) F margin selected x p ∧
      chosenCompactCoreRequests (reach := reach) F margin selected y q = chosenCompactCoreRequests (reach := reach) F margin selected x p := by
  have hc := actualRunCandidateCodes_congr_of_normalized_code F hcoarse R margin hmesh hL (hexcl x) (hexcl y)
  constructor
  · unfold chosenActiveRunRequests
    rw [hc]
    apply Finset.filter_congr
    intro code hcode
    rw [wholeClassLookupCode_active_test_congr selected codes catalogue hbound hlookup code (hcandidate x p hcode)]
  · unfold chosenCompactCoreRequests
    rw [hc]
    apply Finset.filter_congr
    intro code hcode
    rw [wholeClassLookupCode_compact_test_congr selected codes catalogue hbound hlookup code (hcandidate x p hcode)]

end

end ContinuousRectangleTilings

end

/-!
# Exact charge normalization of literal run transfers

A physical translation changes the normal interval start and the
transverse projected coefficient together. The complete face-owner
transfer therefore has a literal relative-coordinate formula, retaining
both owners and the original normal interval length.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem chargeShift_mk {d : ℕ} (P : Finset (Box d)) (g : Site d) (f : LaurentRing d) :
    chargeShift P g (Ideal.Quotient.mk (rectangleChargeIdeal P) f) =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g * f) := by
  rw [map_mul]
  rfl

theorem site_normal_transverse_split (i : Fin 4) (g : Site 4) :
    g = Pi.single i (g i) + insertZeroSite i (Fin.removeNth i g) := by
  have hg : Fin.insertNth (α := fun _ : Fin 4 => ℤ) i (g i) (Fin.removeNth i g) = g :=
    Fin.insertNth_eq_iff.mpr ⟨rfl, rfl⟩
  rw [insertNth_site_split] at hg
  exact hg.symm

theorem projectedExtrusionChargeMap_chargeShift (P : Finset (Box 4)) (i : Fin 4)
    (start : ℤ) (L : ℕ) (hL : ∀ R ∈ P, (R i : ℕ) ∣ L)
    (g : Site 4) (c : RectangleChargeRing (deleteAxisPalette P i)) :
    chargeShift P g (projectedExtrusionChargeMap P i start L hL c) =
      projectedExtrusionChargeMap P i (start + g i) L hL
        (chargeShift (deleteAxisPalette P i) (Fin.removeNth i g) c) := by
  refine Quotient.inductionOn' c ?_
  intro f
  change chargeShift P g (projectedExtrusionChargeMap P i start L hL
      (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f)) =
    projectedExtrusionChargeMap P i (start + g i) L hL
      (chargeShift (deleteAxisPalette P i) (Fin.removeNth i g)
        (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f))
  have hm : chargeShift (deleteAxisPalette P i) (Fin.removeNth i g)
      (Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i)) f) =
      Ideal.Quotient.mk (rectangleChargeIdeal (deleteAxisPalette P i))
        (latticeMonomial (Fin.removeNth i g) * f) := chargeShift_mk _ _ _
  rw [hm, projectedExtrusionChargeMap_mk, projectedExtrusionChargeMap_mk]
  simp only [map_mul, insertedLaurentCharge_monomial]
  have hg : Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) =
      (((chargeCoordinate P i) ^ (g i) : (RectangleChargeRing P)ˣ) : RectangleChargeRing P) *
        Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial (insertZeroSite i (Fin.removeNth i g))) := by
    calc
      _ = faceChargeMonomial P (Pi.single i (g i) + insertZeroSite i (Fin.removeNth i g)) :=
        congrArg (faceChargeMonomial P) (site_normal_transverse_split i g)
      _ = _ := by rw [faceChargeMonomial_add, faceChargeMonomial_axis]; rfl
  change Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) *
    (intervalFactorCharge (chargeCoordinate P i) start L * insertedLaurentCharge P i f) = _
  rw [hg]
  simp only [intervalFactorCharge, zpow_add, Units.val_mul]
  ring

theorem projectedRunChargeMap_chargeShift (P : Finset (Box 4)) (i : Fin 4) (M : ℕ)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (start : ℤ) (L : ℕ) (hML : M ∣ L)
    (g : Site 4) (c : RectangleChargeRing (deleteAxisPalette P i)) :
    chargeShift P g (projectedRunChargeMap P i M hM start L hML c) =
      projectedRunChargeMap P i M hM (start + g i) L hML
        (chargeShift (deleteAxisPalette P i) (Fin.removeNth i g) c) :=
  projectedExtrusionChargeMap_chargeShift P i start L _ g c

theorem faceOwnerCharge_chargeShift_translate {P : Finset (Box 4)}
    (D E H : HalfOpenLatticeBox 4) (g : Site 4) (c : RectangleChargeRing P) :
    chargeShift P g (faceOwnerCharge D E H c) =
      faceOwnerCharge (D.translate g) (E.translate g) (H.translate g) (chargeShift P g c) := by
  have hinj (A B : HalfOpenLatticeBox 4) : A.translate g = B.translate g ↔ A = B :=
    (HalfOpenLatticeBox.translate_injective g).eq_iff
  simp only [faceOwnerCharge, hinj, map_add]
  split_ifs <;> simp only [map_neg, map_zero]

theorem normalize_literal_run_transfer (P : Finset (Box 4)) (i : Fin 4) (M : ℕ)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (start : ℤ) (L : ℕ) (hML : M ∣ L)
    (D E H : HalfOpenLatticeBox 4) (p : Site 4) (c : RectangleChargeRing (deleteAxisPalette P i)) :
    chargeShift P (-p) (faceOwnerCharge D E (H.translate p) (projectedRunChargeMap P i M hM start L hML c)) =
      faceOwnerCharge (D.translate (-p)) (E.translate (-p)) H
        (projectedRunChargeMap P i M hM (start - p i) L hML
          (chargeShift (deleteAxisPalette P i) (Fin.removeNth i (-p)) c)) := by
  rw [faceOwnerCharge_chargeShift_translate, projectedRunChargeMap_chargeShift,
    HalfOpenLatticeBox.translate_neg_cancel]
  rfl

theorem normalize_run_transfer_from_relative_source (P : Finset (Box 4)) (i : Fin 4) (M : ℕ)
    (hM : ∀ R ∈ P, (R i : ℕ) ∣ M) (relativeStart : ℤ) (L : ℕ) (hML : M ∣ L)
    (D E H : HalfOpenLatticeBox 4) (p sourceOffset : Site 4)
    (c : RectangleChargeRing (deleteAxisPalette P i)) :
    chargeShift P (-p) (faceOwnerCharge (D.translate p) (E.translate p) (H.translate p)
      (projectedRunChargeMap P i M hM ((p + sourceOffset) i + relativeStart) L hML
        (chargeShift (deleteAxisPalette P i) (Fin.removeNth i (p + sourceOffset)) c))) =
      faceOwnerCharge D E H
        (projectedRunChargeMap P i M hM (sourceOffset i + relativeStart) L hML
          (chargeShift (deleteAxisPalette P i) (Fin.removeNth i sourceOffset) c)) := by
  rw [normalize_literal_run_transfer]
  simp only [HalfOpenLatticeBox.translate_neg_cancel]
  have hstart : (p + sourceOffset) i + relativeStart - p i = sourceOffset i + relativeStart := by
    simp only [Pi.add_apply]
    omega
  have hsite : Fin.removeNth i (-p) + Fin.removeNth i (p + sourceOffset) = Fin.removeNth i sourceOffset := by
    funext j
    change -p (i.succAbove j) + (p (i.succAbove j) + sourceOffset (i.succAbove j)) = sourceOffset (i.succAbove j)
    omega
  rw [hstart, chargeShift_add, hsite]

end ContinuousRectangleTilings

end

/-!
# Literal original-run source targets determined by the complete finite key

The target uses the actual decoded owner pair and the selected relative
whole-class route. Normalization is proved from the physical route,
including source offset and interval start. Equality of retained tuple
lookups and actual candidate charts transports the entire source target.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}





theorem RunCandidateCoordinates.matches_selected_edge_unique {c : RunCandidateCoordinates R}
    {data : WholeClassRunTuple P R M base h0 A window N} {e f : ChosenDirectedRunEdge data}
    (he : c.MatchesSelectedEdge data e) (hf : c.MatchesSelectedEdge data f) : e = f := by
  apply chosenDirectedEdgeDescriptor_injective data c.source.lower
  exact Prod.ext (he.1.symm.trans hf.1)
    (Prod.ext (he.2.1.trans hf.2.1.symm) (he.2.2.1.trans hf.2.2.1.symm))





theorem relativeOriginalRunTarget_of_matches
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (c : RunCandidateCoordinates R) (data : WholeClassRunTuple P R M base h0 A window N)
    (hactive : c.IsChosenActiveEdge (some data)) (e : ChosenDirectedRunEdge data)
    (he : c.MatchesSelectedEdge data e) (H : HalfOpenLatticeBox 4) :
    relativeOriginalRunTarget hM negative c (some data) H =
      faceOwnerCharge c.toOwner c.fromOwner H
        (projectedRunChargeMap P e.axis M (fun C hC => hM C hC e.axis)
          (c.source.lower e.axis + (data.route e.axis e.active).region.lower e.axis)
          (M * data.template.tails e.axis) (dvd_mul_right M _)
          (chargeShift (deleteAxisPalette P e.axis) (Fin.removeNth e.axis c.source.lower)
            (signedRunTransfer negative ((data.route e.axis e.active).weight e.fromIndex e.toIndex)))) := by
  simp only [relativeOriginalRunTarget, dif_pos hactive]
  have heq : c.chosenSelectedEdge data hactive = e := c.matches_selected_edge_unique
    (c.exists_selected_edge data hactive).choose_spec he
  cases heq
  rfl

theorem normalized_actual_edge_eq_relativeOriginalRunTarget
    {nearFactor gap reach : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N)
    (hreal : data.IsRealized F margin hexcl x (p + c.source.lower))
    (hactive : c.IsChosenActiveEdge (some data)) (e : ChosenDirectedRunEdge data)
    (he : c.MatchesSelectedEdge data e) (H : HalfOpenLatticeBox 4) :
    let source := p + c.source.lower
    let routing := (data.route e.axis e.active).routing F x source (hreal.2 e.axis e.active)
    chargeShift P (-p)
      (faceOwnerCharge (((data.route e.axis e.active).owner e.toIndex).translate source)
        (((data.route e.axis e.active).owner e.fromIndex).translate source) (H.translate p)
        (projectedRunChargeMap P e.axis M (fun C hC => hM C hC e.axis)
          (((data.route e.axis e.active).region.translate source).lower e.axis)
          (M * data.template.tails e.axis) (dvd_mul_right M _)
          (signedRunTransfer negative (routing.weight e.fromIndex e.toIndex)))) =
      relativeOriginalRunTarget hM negative c (some data) H := by
  dsimp only
  rw [relativeOriginalRunTarget_of_matches hM negative c data hactive e he H,
    RelativeRunRouting.routing_weight]
  have hsign (g : Site 3) (w : RectangleChargeRing (deleteAxisPalette P e.axis)) :
      signedRunTransfer negative (chargeShift (deleteAxisPalette P e.axis) g w) =
        chargeShift (deleteAxisPalette P e.axis) g (signedRunTransfer negative w) := by
    cases negative <;> simp only [signedRunTransfer, Bool.false_eq_true, if_false, if_true, map_neg]
  rw [hsign]
  have hfrom : ((data.route e.axis e.active).owner e.fromIndex).translate (p + c.source.lower) = c.fromOwner.translate p := by
    rw [← he.2.1, HalfOpenLatticeBox.translate_add]
  have hto : ((data.route e.axis e.active).owner e.toIndex).translate (p + c.source.lower) = c.toOwner.translate p := by
    rw [← he.2.2.1, HalfOpenLatticeBox.translate_add]
  rw [hfrom, hto]
  exact normalize_run_transfer_from_relative_source P e.axis M (fun C hC => hM C hC e.axis)
    ((data.route e.axis e.active).region.lower e.axis) (M * data.template.tails e.axis) (dvd_mul_right M _)
    c.toOwner c.fromOwner H p c.source.lower (signedRunTransfer negative ((data.route e.axis e.active).weight e.fromIndex e.toIndex))



theorem originalRunCodeTarget_congr
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (codes : Finset ℕ) (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (code : ℕ) (hc : code ∈ codes) (H : HalfOpenLatticeBox 4) :
    originalRunCodeTarget selected hM negative x p code H = originalRunCodeTarget selected hM negative y q code H := by
  cases hd : decodeRunCandidateCoordinates R code with
  | none => simp only [originalRunCodeTarget, hd]
  | some c =>
    have hv := wholeClassLookupCode_readback selected codes catalogue hbound he code hc hd
    simp only [originalRunCodeTarget, hd, hv]



theorem originalRunSourceTarget_congr
    {nearFactor gap reach L : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (codes : Finset ℕ) (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hL : reach + 12 * F.scale ≤ L)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hcandidate : ∀ x p, actualRunCandidateCodes F R reach margin x p ⊆ codes)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (hcoarse : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (hlookup : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (H : HalfOpenLatticeBox 4) :
    originalRunSourceTarget (reach := reach) F margin selected hM negative x p H =
      originalRunSourceTarget (reach := reach) F margin selected hM negative y q H := by
  have hfields := actual_selected_request_fields_congr selected codes catalogue hbound F margin hmesh hL
    hexcl hcandidate hcoarse hlookup
  unfold originalRunSourceTarget
  rw [hfields.1]
  apply Finset.sum_congr rfl
  intro code hcode
  have hc : code ∈ codes := hcandidate x p
    ((mem_chosenActiveRunRequests_iff F margin selected x p code).mp hcode).1
  exact originalRunCodeTarget_congr selected hM negative codes catalogue hbound hlookup code hc H

end

end ContinuousRectangleTilings

end

/-!
# Actual compact source targets from the complete finite key

The bounded core is kept at its literal position relative to the actual
request anchor. Its vector uses actual coarse-owner assignment, rather
than intersection with an arbitrary unverified owner box.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



theorem normalizedRelativeRegionVector_congr {d nearFactor gap W L : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (P : Finset (Box d))
    {x y : FreeBinaryShift d} {p q : Site d}
    (he : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (U : Finset (Site d)) (hU : ∀ z ∈ U, z ∈ latticeCube d W)
    (hW : W ≤ L) (H : HalfOpenLatticeBox d) :
    normalizedRelativeRegionVector F P x p U H = normalizedRelativeRegionVector F P y q U H := by
  have hnear : ∀ z ∈ U.image (fun w => p + w), CoordinateDistLE L z p := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    intro i
    have hb := (mem_latticeCube w).mp (hU w hw) i
    have hl : (W : ℤ) ≤ L := by exact_mod_cast hW
    simpa only [Pi.add_apply, add_sub_cancel_left] using hb.trans hl
  have h := normalizedActualCarrierVector_transport F he P (U.image (fun z => p + z))
    (H.translate p) hnear
  have hregion : (U.image (fun z => p + z)).image (fun z => q - p + z) = U.image (fun z => q + z) := by
    rw [siteImage_translate_add, sub_add_cancel]
  have howner : (H.translate p).translate (q - p) = H.translate q := by
    rw [HalfOpenLatticeBox.translate_add, sub_add_cancel]
  rw [hregion, howner] at h
  exact h.symm

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}



theorem relativeCompactCoreRegion_atAnchor (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N) (p : Site 4) :
    (relativeCompactCoreRegion c data).image (fun z => p + z) =
      runGeometryCells (runGeometryBox (p + c.source.lower + data.family.origin) data.template.core) := by
  rw [relativeCompactCoreRegion, runGeometryCells_eq_finsetCells_palette,
    ← HalfOpenLatticeBox.finsetCells_translate_image]
  congr 1
  ext i <;> simp only [runGeometryBox, HalfOpenLatticeBox.translate, Pi.add_apply] <;> omega

theorem relativeCompactCoreRegion_bound {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (margin : ℕ)
    (p : Site 4) {code : ℕ} (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N)
    (hcandidate : code ∈ actualRunCandidateCodes F R reach margin x p)
    (hdecode : decodeRunCandidateCoordinates R code = some c)
    (hcore : c.IsChosenCompactCore (some data)) :
    ∀ z ∈ relativeCompactCoreRegion c data,
      z ∈ latticeCube 4 (3 * F.scale + (base + M + h0)) := by
  have howner := chosen_compact_core_owner_readback F x margin p (data := data) hcandidate hdecode hcore
  intro z hz
  have hz' := ((runGeometryBox (c.source.lower + data.family.origin) data.template.core).mem_finsetCells_iff z).mp hz
  apply (mem_latticeCube z).mpr
  intro i
  have hpoint := F.boxAt_contains x (p + c.source.lower + data.family.origin) i
  have hwidth := (F.boxAt_width x (p + c.source.lower + data.family.origin) i).2
  have hlow := congrFun howner.2 i
  have hb : (data.template.core i : ℤ) < (base + M + h0 : ℕ) := by
    exact_mod_cast (data.template.bounds i).2.1
  have hzi := hz' i
  change (c.source.lower i + data.family.origin i ≤ z i ∧
    z i < c.source.lower i + data.family.origin i + (data.template.core i : ℤ)) at hzi
  simp only [Pi.add_apply] at hpoint
  have hnonneg : 0 ≤ z i := by omega
  rw [abs_of_nonneg hnonneg]
  push_cast
  omega



theorem compactCodeRegion_congr
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (codes : Finset ℕ) (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (code : ℕ) (hc : code ∈ codes) : compactCodeRegion selected x p code = compactCodeRegion selected y q code := by
  cases hd : decodeRunCandidateCoordinates R code with
  | none => simp only [compactCodeRegion, hd]
  | some c =>
    have hv := wholeClassLookupCode_readback selected codes catalogue hbound he code hc hd
    simp only [compactCodeRegion, hd, hv]

theorem compactCodeRegion_bound {nearFactor gap reach : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (p : Site 4) {code : ℕ}
    (hcode : code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x p) :
    ∀ z ∈ compactCodeRegion selected x p code,
      z ∈ latticeCube 4 (3 * F.scale + (base + M + h0)) := by
  obtain ⟨hcan, c, hd, hcore⟩ := (mem_chosenCompactCoreRequests_iff F margin selected x p code).mp hcode
  cases hs : selected c.sourcePhase c.rank x (p + c.source.lower) with
  | none => simp only [hs, RunCandidateCoordinates.IsChosenCompactCore] at hcore
  | some data =>
    rw [hs] at hcore
    simp only [compactCodeRegion, hd, hs, if_pos hcore]
    exact relativeCompactCoreRegion_bound F x margin p c data hcan hd hcore



theorem normalized_actual_core_eq_compactCodeTarget {nearFactor gap : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (negative : Bool)
    (x : FreeBinaryShift 4) (p : Site 4) (code : ℕ) (c : RunCandidateCoordinates R)
    (data : WholeClassRunTuple P R M base h0 A window N)
    (hdecode : decodeRunCandidateCoordinates R code = some c)
    (hselected : selected c.sourcePhase c.rank x (p + c.source.lower) = some data)
    (hcore : c.IsChosenCompactCore (some data)) (H : HalfOpenLatticeBox 4) :
    chargeShift P (-p) (signedRunTransfer negative
      (actualCarrierVector F x P (runGeometryCells
        (runGeometryBox (p + c.source.lower + data.family.origin) data.template.core)) (H.translate p))) =
      compactCodeTarget F selected negative x p code H := by
  simp only [compactCodeTarget, compactCodeRegion, hdecode, hselected, if_pos hcore,
    normalizedRelativeRegionVector, relativeCompactCoreRegion_atAnchor, normalizedActualCarrierVector]
  cases negative <;> simp only [signedRunTransfer, Bool.false_eq_true, if_false, if_true, map_neg]

theorem compactCodeTarget_congr {nearFactor gap reach L : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (negative : Bool)
    (codes : Finset ℕ) (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (hcoarse : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (hlookup : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (hW : 3 * F.scale + (base + M + h0) ≤ L)
    (code : ℕ) (hc : code ∈ codes)
    (hcode : code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x p)
    (H : HalfOpenLatticeBox 4) :
    compactCodeTarget F selected negative x p code H = compactCodeTarget F selected negative y q code H := by
  unfold compactCodeTarget
  rw [← compactCodeRegion_congr selected codes catalogue hbound hlookup code hc]
  rw [normalizedRelativeRegionVector_congr F P hcoarse _
    (compactCodeRegion_bound F margin selected x p hcode) hW H]



theorem compactSourceTarget_congr {nearFactor gap reach L : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (negative : Bool)
    (codes : Finset ℕ) (catalogue : Finset (Option (WholeClassRunTuple P R M base h0 A window N)))
    (hbound : ∀ x p code, code ∈ codes → wholeClassLookupValue selected x p code ∈ catalogue)
    (hmesh : ∀ i, (R i : ℕ) ≤ F.scale) (hL : reach + 12 * F.scale ≤ L)
    (hW : 3 * F.scale + (base + M + h0) ≤ L)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hcandidate : ∀ x p, actualRunCandidateCodes F R reach margin x p ⊆ codes)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (hcoarse : normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q)
    (hlookup : wholeClassLookupCode selected codes catalogue hbound x p = wholeClassLookupCode selected codes catalogue hbound y q)
    (H : HalfOpenLatticeBox 4) :
    compactSourceTarget (reach := reach) F margin selected negative x p H =
      compactSourceTarget (reach := reach) F margin selected negative y q H := by
  have hfields := actual_selected_request_fields_congr selected codes catalogue hbound F margin hmesh hL
    hexcl hcandidate hcoarse hlookup
  unfold compactSourceTarget
  rw [hfields.2]
  apply Finset.sum_congr rfl
  intro code hcode
  have hc : code ∈ codes := hcandidate x p
    ((mem_chosenCompactCoreRequests_iff F margin selected x p code).mp hcode).1
  exact compactCodeTarget_congr F margin selected negative codes catalogue hbound hcoarse hlookup hW code hc hcode H

end

end ContinuousRectangleTilings

end

/-!
# A finite key for the entire tagged actual source current

All outer signed coefficient copies retain their own macrobox, phase and
whole-class lookup table. The physical compact and original-run targets
factor through the resulting finite key. Its cardinality is used only
for coherent selection after the geometric scale has been fixed.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

section

variable {I : Type*} [Fintype I] {P : Finset (Box 4)} {M base h0 A window N : ℕ}
    {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (boxes : I → Box 4)
    (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) M base h0 A window N)
    (codes : I → Finset ℕ)
    (catalogue : ∀ tag, Finset (Option (WholeClassRunTuple P (boxes tag) M base h0 A window N)))
    (hbound : ∀ tag x p code, code ∈ codes tag → wholeClassLookupValue (selected tag) x p code ∈ catalogue tag)





theorem actualSourceCurrentKey_isLocallyConstant (L : ℕ)
    (hlocal : ∀ tag phase rank p, IsLocallyConstant (fun x => selected tag phase rank x p))
    (p : Site 4) : IsLocallyConstant (fun x => actualSourceCurrentKey F boxes selected codes catalogue hbound L x p) := by
  have htuple : IsLocallyConstant (fun x => fun tag =>
      wholeClassLookupCode (selected tag) (codes tag) (catalogue tag) (hbound tag) x p) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have ht (tag : I) : ∀ᶠ y in 𝓝 x,
        wholeClassLookupCode (selected tag) (codes tag) (catalogue tag) (hbound tag) y p =
          wholeClassLookupCode (selected tag) (codes tag) (catalogue tag) (hbound tag) x p :=
      (wholeClassLookupCode_isLocallyConstant (selected tag) (codes tag) (catalogue tag) (hbound tag) (hlocal tag) p).eventually_eq x
    filter_upwards [Filter.eventually_all.mpr ht] with y hy
    exact funext hy
  exact (normalizedCoarseChartCode_isLocallyConstant F L p).prodMk htuple

omit [Fintype I] in
theorem actualSourceCurrentKey_translate (L : ℕ)
    (hshift : ∀ tag phase rank g x p,
      selected tag phase rank (shiftFree g x) (g + p) = selected tag phase rank x p)
    (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) :
    actualSourceCurrentKey F boxes selected codes catalogue hbound L (shiftFree g x) (g + p) =
      actualSourceCurrentKey F boxes selected codes catalogue hbound L x p := by
  apply Prod.ext
  · exact normalizedCoarseChartCode_translate F L g x p
  · funext tag
    exact wholeClassLookupCode_translate (selected tag) (codes tag) (catalogue tag) (hbound tag) (hshift tag) g x p



theorem taggedActualSourceTarget_congr {reach L : ℕ} (margin : ℕ)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool)
    (hmesh : ∀ tag i, (boxes tag i : ℕ) ≤ F.scale) (hL : reach + 12 * F.scale ≤ L)
    (hW : 3 * F.scale + (base + M + h0) ≤ L)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin))
    (hcandidate : ∀ tag x p, actualRunCandidateCodes F (boxes tag) reach margin x p ⊆ codes tag)
    {x y : FreeBinaryShift 4} {p q : Site 4}
    (he : actualSourceCurrentKey F boxes selected codes catalogue hbound L x p =
      actualSourceCurrentKey F boxes selected codes catalogue hbound L y q) (H : HalfOpenLatticeBox 4) :
    taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H =
      taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative y q H := by
  have hc := congrArg Prod.fst he
  have ht := congrArg Prod.snd he
  unfold taggedActualSourceTarget
  apply Finset.sum_congr rfl
  intro tag _
  have htag := congrFun ht tag
  change normalizedCoarseChartCode F L x p = normalizedCoarseChartCode F L y q at hc
  change wholeClassLookupCode (selected tag) (codes tag) (catalogue tag) (hbound tag) x p =
    wholeClassLookupCode (selected tag) (codes tag) (catalogue tag) (hbound tag) y q at htag
  rw [compactSourceTarget_congr F margin (selected tag) (negative tag) (codes tag) (catalogue tag)
    (hbound tag) (hmesh tag) hL hW (fun x phase => hexcl x tag phase) (hcandidate tag) hc htag H]
  rw [originalRunSourceTarget_congr F margin (selected tag) hM (negative tag) (codes tag) (catalogue tag)
    (hbound tag) (hmesh tag) hL (fun x phase => hexcl x tag phase) (hcandidate tag) hc htag H]

end



theorem realizedKeyTarget_readback {X Key H G : Type*} [Zero G]
    (key : X → Key) (target : X → H → G)
    (hcongr : ∀ x y, key x = key y → target x = target y) (x : X) :
    realizedKeyTarget key target (key x) = target x := by
  funext h
  have hx : ∃ y, key y = key x := ⟨x, rfl⟩
  simp only [realizedKeyTarget, dif_pos hx]
  exact congrFun (hcongr hx.choose x hx.choose_spec) h

/-- Complete tagged source currents and private-color metadata suffice
for coherent selection of the actual positive family. All charge and
physical-hole congruence tests are proved in the preceding leaves. -/
theorem exists_coherent_tagged_actual_source_family_selection
    {I : Type*} [Fintype I] {P : Finset (Box 4)} {M base h0 A window N : ℕ}
    {nearFactor gap reach L endpointA regionWindow extent pitch clearance terminal g0 B0 G : ℕ}
    {movie : Fin 4} {Extra Y : Type*} [Finite Extra]
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4)
    (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) M base h0 A window N)
    (codes : I → Finset ℕ)
    (catalogue : ∀ tag, Finset (Option (WholeClassRunTuple P (boxes tag) M base h0 A window N)))
    (hbound : ∀ tag x p code, code ∈ codes tag → wholeClassLookupValue (selected tag) x p code ∈ catalogue tag)
    (hlocal : ∀ tag phase rank p, IsLocallyConstant (fun x => selected tag phase rank x p))
    (hshift : ∀ tag phase rank g x p,
      selected tag phase rank (shiftFree g x) (g + p) = selected tag phase rank x p)
    (extra : FreeBinaryShift 4 → Site 4 → Extra)
    (hExtraLocal : ∀ p, IsLocallyConstant (fun x => extra x p))
    (hExtraShift : ∀ g x p, extra (shiftFree g x) (g + p) = extra x p)
    (margin : ℕ) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool)
    (hmesh : ∀ tag i, (boxes tag i : ℕ) ≤ F.scale) (hL : reach + 12 * F.scale ≤ L)
    (hW : 3 * F.scale + (base + M + h0) ≤ L)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin))
    (hcandidate : ∀ tag x p, actualRunCandidateCodes F (boxes tag) reach margin x p ⊆ codes tag)
    (family : Y → RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (Allowed : (ActualSourceCurrentKey F boxes codes catalogue L × Extra) → Y → Prop)
    (hwindow : regionWindow ≤ L) (hA : endpointA * F.scale ≤ L)
    (hexists : ∀ x p, ∃ certificate : Y,
      Allowed (actualSourceCurrentKey F boxes selected codes catalogue hbound L x p, extra x p) certificate ∧
      (∀ center ∈ (family certificate).centers, ∀ i,
        p i + center i ∈ actualEndpointLevels F x endpointA p i) ∧
      (family certificate).PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ D, (family certificate).positiveRegion.normalizedVector F x p D =
        taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p D) :
    ∃ chosen : FreeBinaryShift 4 → Site 4 → Y,
      (∀ x p, Allowed (actualSourceCurrentKey F boxes selected codes catalogue hbound L x p, extra x p) (chosen x p) ∧
        (∀ center ∈ (family (chosen x p)).centers, ∀ i,
          p i + center i ∈ actualEndpointLevels F x endpointA p i) ∧
        (family (chosen x p)).PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ D, (family (chosen x p)).positiveRegion.normalizedVector F x p D =
          taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p D) ∧
      (∀ p, IsLocallyConstant (fun x => chosen x p)) ∧
      (∀ g x p, chosen (shiftFree g x) (g + p) = chosen x p) ∧
      ∃ S : Finset Y, ∀ x p, chosen x p ∈ S := by
  let key := fun x p => (actualSourceCurrentKey F boxes selected codes catalogue hbound L x p, extra x p)
  let current := fun xp : FreeBinaryShift 4 × Site 4 =>
    taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative xp.1 xp.2
  have hcongr : ∀ xp yq : FreeBinaryShift 4 × Site 4, key xp.1 xp.2 = key yq.1 yq.2 → current xp = current yq := by
    intro xp yq he
    funext D
    exact taggedActualSourceTarget_congr F boxes selected codes catalogue hbound margin hM negative
      hmesh hL hW hexcl hcandidate (congrArg Prod.fst he) D
  let target := realizedKeyTarget (fun xp : FreeBinaryShift 4 × Site 4 => key xp.1 xp.2) current
  have htarget (x : FreeBinaryShift 4) (p : Site 4) : target (key x p) = current (x, p) :=
    realizedKeyTarget_readback _ current hcongr (x, p)
  have hkl (p : Site 4) : IsLocallyConstant (fun x => key x p) :=
    (actualSourceCurrentKey_isLocallyConstant F boxes selected codes catalogue hbound L hlocal p).prodMk (hExtraLocal p)
  have hks (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) : key (shiftFree g x) (g + p) = key x p := by
    exact Prod.ext (actualSourceCurrentKey_translate F boxes selected codes catalogue hbound L hshift g x p)
      (hExtraShift g x p)
  have hpoint (x : FreeBinaryShift 4) (p : Site 4) : ∃ certificate : Y,
      Allowed (key x p) certificate ∧
      (∀ center ∈ (family certificate).centers, ∀ i,
        p i + center i ∈ actualEndpointLevels F x endpointA p i) ∧
      (family certificate).PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ D, (family certificate).positiveRegion.normalizedVector F x p D = target (key x p) D := by
    obtain ⟨certificate, hallow, hreal, hphysical, hvector⟩ := hexists x p
    refine ⟨certificate, hallow, hreal, hphysical, ?_⟩
    intro D
    rw [htarget]
    exact hvector D
  obtain ⟨chosen, hchosen, hl, hs, hfinite⟩ :=
    exists_coherent_directional_protected_family_selection F key hkl hks family Allowed target hwindow hA hpoint
  refine ⟨chosen, ?_, hl, hs, hfinite⟩
  intro x p
  obtain ⟨ha, hr, hd, hv⟩ := hchosen x p
  refine ⟨ha, hr, hd, ?_⟩
  intro D
  rw [htarget] at hv
  exact hv D

end ContinuousRectangleTilings

end

/-!
# Complete actual nonzero-edge currents of selected whole classes

The edge sum retains every active axis and both directed owner slots.
Its literal physical vector equals the four original rods together, also
at owners outside their supports. Zero relative edges are removed only
after proving that their full physical transfer is zero.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}





theorem WholeClassRunTuple.physicalEdgeVector_eq_zero
    (data : WholeClassRunTuple P R M base h0 A window N)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (source : Site 4) (e : ChosenDirectedRunEdge data)
    (he : (data.route e.axis e.active).weight e.fromIndex e.toIndex = 0) (H : HalfOpenLatticeBox 4) :
    data.physicalEdgeVector hM negative source e H = 0 := by
  simp [physicalEdgeVector, he, signedRunTransfer, faceOwnerCharge]

theorem VariableRunTemplate.translated_rod_cells_empty_of_tail_zero
    {d : ℕ} {C : AlignedAnchorClass d} (T : VariableRunTemplate C M base h0)
    (source : Site d) (i : Fin d) (hi : T.tails i = 0) :
    runGeometryCells ((T.rod i).translate source) = ∅ := by
  have he := T.rod_normal_length i
  rw [hi, Nat.mul_zero, Nat.cast_zero, add_zero] at he
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have hzi := (mem_runGeometryCells _ z).mp hz i
  change source i + (T.rod i).lower i ≤ z i ∧ z i < source i + (T.rod i).upper i at hzi
  omega

theorem WholeClassRunTuple.full_actual_all_signed_edge_vector
    {nearFactor gap meshBound reach : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (hMpos : 0 < M) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (negative : Bool) (H : HalfOpenLatticeBox 4) :
    (∑ e : ChosenDirectedRunEdge data, data.physicalEdgeVector hM negative source e H) =
      ∑ i : Fin 4, signedRunTransfer negative
        (actualCarrierVector F x P (runGeometryCells ((data.template.rod i).translate source)) H) := by
  let f := fun i : Fin 4 => signedRunTransfer negative
    (actualCarrierVector F x P (runGeometryCells ((data.template.rod i).translate source)) H)
  have hzero (i : Fin 4) (hi : data.template.tails i = 0) : f i = 0 := by
    simp only [f, data.template.translated_rod_cells_empty_of_tail_zero source i hi,
      actualCarrierVector, actualCarrierFragment, Finset.filter_empty, finiteRegionCharge, Finset.sum_empty]
    cases negative <;> simp [signedRunTransfer]
  calc
    _ = ∑ i : {i : Fin 4 // data.template.tails i ≠ 0},
        ∑ e : Fin (data.route i.val i.property).count × Fin (data.route i.val i.property).count,
          data.physicalEdgeVector hM negative source ⟨i.val, i.property, e.1, e.2⟩ H := by
      let g := fun e : (Σ i : {i : Fin 4 // data.template.tails i ≠ 0},
          Fin (data.route i.val i.property).count × Fin (data.route i.val i.property).count) =>
        data.physicalEdgeVector hM negative source ⟨e.1.val, e.1.property, e.2.1, e.2.2⟩ H
      exact (Fintype.sum_equiv (chosenRunEdgeSigmaEquiv data) _ g (fun e => rfl)).trans
        (Fintype.sum_sigma g)
    _ = ∑ i : {i : Fin 4 // data.template.tails i ≠ 0}, f i.val := by
      apply Finset.sum_congr rfl
      intro i _
      have h := data.full_actual_signed_edge_vector F margin hexcl hmesh hreach x source hreal hMpos hM
        i.val i.property negative H
      dsimp only at h
      simp_rw [RelativeRunRouting.routing_weight] at h
      simpa only [WholeClassRunTuple.physicalEdgeVector, f, data.rod_eq] using h
    _ = ∑ i ∈ (Finset.univ : Finset (Fin 4)).filter (fun i => data.template.tails i ≠ 0), f i :=
      (Finset.sum_subtype _ (by simp) f).symm
    _ = ∑ i : Fin 4, f i := by
      apply Finset.sum_filter_of_ne
      intro i _ hn
      exact fun hz => hn (hzero i hz)

theorem WholeClassRunTuple.full_actual_all_nonzero_signed_edge_vector
    {nearFactor gap meshBound reach : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (hMpos : 0 < M) (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (negative : Bool) (H : HalfOpenLatticeBox 4) :
    (∑ e : NonzeroChosenRunEdge data, data.physicalEdgeVector hM negative source e.val H) =
      ∑ i : Fin 4, signedRunTransfer negative
        (actualCarrierVector F x P (runGeometryCells ((data.template.rod i).translate source)) H) := by
  rw [← data.full_actual_all_signed_edge_vector F margin hexcl hmesh hreach x source hreal hMpos hM negative H]
  rw [← Finset.sum_subtype ((Finset.univ : Finset (ChosenDirectedRunEdge data)).filter
    (fun e => (data.route e.axis e.active).weight e.fromIndex e.toIndex ≠ 0)) (by simp)
      (fun e => data.physicalEdgeVector hM negative source e H)]
  apply Finset.sum_filter_of_ne
  intro e _ hn
  exact fun hz => hn (data.physicalEdgeVector_eq_zero hM negative source e hz H)

end



theorem signedRunTransfer_add {G : Type*} [AddCommGroup G] (negative : Bool) (a b : G) :
    signedRunTransfer negative (a + b) = signedRunTransfer negative a + signedRunTransfer negative b := by
  cases negative
  · rfl
  · change -(a + b) = -a + -b
    abel

theorem signedRunTransfer_sum {G ι : Type*} [AddCommGroup G] (negative : Bool) (S : Finset ι) (f : ι → G) :
    signedRunTransfer negative (∑ i ∈ S, f i) = ∑ i ∈ S, signedRunTransfer negative (f i) := by
  cases negative <;> simp [signedRunTransfer]

/-- The literal signed all-phase macrocurrent, with every original rod
replaced by its actual selected nonzero directed face transfers. -/
theorem signed_tagged_selected_actual_core_edge_current
    {nearFactor gap meshBound reach margin M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (palette P : Finset (Box 4)) (a b : ℕ+) (c : Box 4 → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (hmesh : ∀ tag : MacroCoefficientCopy palette c, ∀ i, (tag.box a b i : ℕ) ≤ meshBound)
    (hscale : meshBound ≤ F.scale) (hreach : 2 * meshBound ≤ reach)
    (hexcl : ∀ (x : FreeBinaryShift 4) (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)),
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin))
    (selected : ∀ tag : MacroCoefficientCopy palette c, WholeClassSelectorFamily P (tag.box a b) M base h0 A window N)
    (hvalid : ∀ tag phase rank x p,
      WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase) phase rank x p
        (selected tag phase rank x p))
    (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ C ∈ P, ∀ i : Fin 4, (C i : ℕ) ∣ M) (reference : Site 4) :
    (∑ tag : MacroCoefficientCopy palette c, ∑ phase : Offset (tag.box a b),
      ∑ D ∈ nearbyAssignedBoxes F x 5 reference,
        ∑ q : LocalClassIndex F x (tag.box a b) phase reach margin D.lower,
          let data := selectedActualClassData F margin (fun x phase => hexcl x tag phase)
            (selected tag) (hvalid tag) x phase D.lower q
          signedRunTransfer tag.negative (actualCarrierVector F x P (runGeometryCells
            (runGeometryBox (D.lower + data.family.origin) data.template.core)) (F.boxAt x reference)) +
            ∑ e : NonzeroChosenRunEdge data, data.physicalEdgeVector hM tag.negative D.lower e.val (F.boxAt x reference)) =
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  have hreplace (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b))
      (source : Site 4) (q : LocalClassIndex F x (tag.box a b) phase reach margin source) :
      let data := selectedActualClassData F margin (fun x phase => hexcl x tag phase)
        (selected tag) (hvalid tag) x phase source q
      signedRunTransfer tag.negative (actualCarrierVector F x P (runGeometryCells
        (runGeometryBox (source + data.family.origin) data.template.core)) (F.boxAt x reference)) +
        (∑ e : NonzeroChosenRunEdge data, data.physicalEdgeVector hM tag.negative source e.val (F.boxAt x reference)) =
        tag.sign • (actualCarrierVector F x P (runGeometryCells
          (runGeometryBox (source + data.family.origin) data.template.core)) (F.boxAt x reference) +
          ∑ i : Fin 4, actualCarrierVector F x P (runGeometryCells ((data.template.rod i).translate source)) (F.boxAt x reference)) := by
    dsimp only
    let data := selectedActualClassData F margin (fun x phase => hexcl x tag phase)
      (selected tag) (hvalid tag) x phase source q
    have hreal := (actual_label_has_selected_whole_class F margin (fun x phase => hexcl x tag phase)
      (selected tag) (hvalid tag) x phase source q).choose_spec.2.1
    rw [MacroCoefficientCopy.sign, integerCopySign_smul_eq_signedRunTransfer]
    change signedRunTransfer tag.negative _ + _ = signedRunTransfer tag.negative _
    rw [signedRunTransfer_add, signedRunTransfer_sum]
    rw [data.full_actual_all_nonzero_signed_edge_vector F margin (fun x phase => hexcl x tag phase)
      (hmesh tag) hreach x source hreal hMpos hM tag.negative (F.boxAt x reference)]
  simp_rw [hreplace]
  exact signed_tagged_selected_actual_core_run_current F x palette P a b c hweights hmesh hscale hreach
    hexcl selected hvalid hP hM reference

end ContinuousRectangleTilings

end

/-!
# Actual source support of compact cores and literal run transfers

A real owner receiving any core or route endpoint forces the actual macro
source into its five-scale incoming chart. Thus additional selected
classes outside that chart have zero literal owner vector; their packet
replacements may be retained whole without changing the current.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem VariableRunTemplate.core_subset {d M base h0 : ℕ} {C : AlignedAnchorClass d}
    (T : VariableRunTemplate C M base h0) :
    (runGeometryBox C.origin T.core).cells ⊆ C.assembledBox.cells := by
  rw [T.assembled_box]
  intro z hz i
  have hzi := hz i
  change C.origin i ≤ z i ∧ z i < C.origin i + (T.core i : ℤ) at hzi
  change C.origin i ≤ z i ∧ z i < C.origin i + ((T.core i + M * T.tails i : ℕ) : ℤ)
  push_cast
  exact ⟨hzi.1, hzi.2.trans_le (by have h : (0 : ℤ) ≤ (M * T.tails i : ℕ) := Nat.cast_nonneg _; push_cast at h; omega)⟩

section

variable {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (x : FreeBinaryShift 4) (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)

include hreal

theorem WholeClassRunTuple.core_owner_incoming_chart
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) {H : HalfOpenLatticeBox 4}
    (hH : H ∈ actualCarrierSlots F x (runGeometryCells
      (runGeometryBox (source + data.family.origin) data.template.core))) :
    F.boxAt x source ∈ nearbyAssignedBoxes F x 5 H.lower := by
  obtain ⟨phase, label, _, _, hfamily⟩ := hreal.1
  obtain ⟨template, hcore, _, _⟩ := data.template.exists_of_eq_translate hfamily
  have horigin := congrArg AlignedAnchorClass.origin hfamily
  obtain ⟨z, hz, hzH⟩ := Finset.mem_image.mp hH
  have hzcore : z ∈ (runGeometryBox
      (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.origin template.core).cells := by
    rw [horigin, hcore]
    exact (mem_runGeometryCells _ _).mp hz
  have hslot : H ∈ actualCarrierSlots F x (runGeometryCells
      (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).family.assembledBox) :=
    Finset.mem_image.mpr ⟨z, (mem_runGeometryCells _ _).mpr (template.core_subset hzcore), hzH⟩
  exact actual_class_owner_incoming_chart F x R phase margin (hexcl x phase) source label hscale hslot

theorem WholeClassRunTuple.core_vector_eq_zero_of_source_outside_chart
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale) (reference : Site 4)
    (href : (F.boxAt x reference).lower = reference)
    (hout : F.boxAt x source ∉ nearbyAssignedBoxes F x 5 reference) :
    actualCarrierVector F x P (runGeometryCells
      (runGeometryBox (source + data.family.origin) data.template.core)) (F.boxAt x reference) = 0 := by
  apply actualCarrierVector_eq_zero_outside
  intro hH
  have h := data.core_owner_incoming_chart F margin hexcl x source hreal hscale hH
  rw [href] at h
  exact hout h

theorem WholeClassRunTuple.route_owner_incoming_chart
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (i : Fin 4) (hi : data.template.tails i ≠ 0) (v : Fin (data.route i hi).count) :
    F.boxAt x source ∈ nearbyAssignedBoxes F x 5 (((data.route i hi).owner v).translate source).lower := by
  obtain ⟨phase, label, _, _, hfamily⟩ := hreal.1
  exact actual_class_owner_incoming_chart F x R phase margin (hexcl x phase) source label hscale
    (data.owner_mem_actual_class_slots F margin hexcl hmesh hreach x source hreal phase label hfamily i hi v)

theorem WholeClassRunTuple.edge_vector_eq_zero_of_source_outside_chart
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (e : ChosenDirectedRunEdge data) (reference : Site 4)
    (href : (F.boxAt x reference).lower = reference)
    (hout : F.boxAt x source ∉ nearbyAssignedBoxes F x 5 reference) :
    data.physicalEdgeVector hM negative source e (F.boxAt x reference) = 0 := by
  have howner (v : Fin (data.route e.axis e.active).count) :
      F.boxAt x reference ≠ ((data.route e.axis e.active).owner v).translate source := by
    intro he
    have h := data.route_owner_incoming_chart F margin hexcl x source hreal hmesh hreach hscale e.axis e.active v
    rw [← he, href] at h
    exact hout h
  simp only [WholeClassRunTuple.physicalEdgeVector, faceOwnerCharge,
    if_neg (howner e.toIndex), if_neg (howner e.fromIndex), add_zero]

end

end ContinuousRectangleTilings

end

/-!
# Completeness of the literal incoming selected-class catalogue

Every selected canonical class whose real source is in the incoming
chart is represented by an actual phase and joint label in that
catalogue. This is stronger than its previously proved injection.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (reference : Site 4)

theorem exists_incomingSelectedClass_of_actual_label
    (phase : Offset R) (source : Site 4) (D : HalfOpenLatticeBox 4)
    (hD : D ∈ nearbyAssignedBoxes F x 5 reference) (hlower : D.lower = source)
    (label : ActualOwnerJointLabel F x R phase reach margin source) :
    ∃ r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference,
      (incomingSelectedClass F margin hexcl selected hvalid x reference r).val =
        (source, relativeRunPhase R phase source, jointLabelRankCode label.val) := by
  subst source
  exact ⟨⟨phase, ⟨D, hD⟩, label⟩, rfl⟩

include hvalid in
theorem selectedWholeClass_has_actual_label (cls : SelectedWholeClassIndex F selected x) :
    ∃ phase : Offset R, ∃ label : ActualOwnerJointLabel F x R phase reach margin cls.val.1,
      relativeRunPhase R phase cls.val.1 = cls.val.2.1 ∧ jointLabelRankCode label.val = cls.val.2.2 := by
  obtain ⟨data, hs⟩ := cls.property.2
  have hv := hvalid cls.val.2.1 cls.val.2.2 x cls.val.1
  rw [hs] at hv
  obtain ⟨phase, label, hp, hr, _⟩ := hv.1.1
  exact ⟨phase, label, hp.trans hv.2.1, hr.trans hv.2.2⟩

theorem mem_incomingSelectedClassCatalogue_iff
    (cls : SelectedWholeClassIndex F selected x) :
    cls ∈ incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference ↔
      F.boxAt x cls.val.1 ∈ nearbyAssignedBoxes F x 5 reference := by
  constructor
  · exact mem_incomingSelectedClassCatalogue_source F margin hexcl selected hvalid x reference
  · intro hsource
    obtain ⟨phase, label, hp, hr⟩ := selectedWholeClass_has_actual_label F margin hexcl selected hvalid x cls
    obtain ⟨r, he⟩ := exists_incomingSelectedClass_of_actual_label F margin hexcl selected hvalid x reference
      phase cls.val.1 (F.boxAt x cls.val.1) hsource cls.property.1 label
    have hcls : incomingSelectedClass F margin hexcl selected hvalid x reference r = cls := by
      apply Subtype.ext
      rw [he, hp, hr]
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, hcls⟩

end

end ContinuousRectangleTilings

end

/-!
# Exact tagged current on the actual incoming request catalogues

The compact-class and nonzero-edge equivalences reindex literal physical
vectors without changing their supports or signs. Outer coefficient
copies, phases, class ranks and both directed edge slots remain present.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    {F : RegulatedFaceFamily 4 nearFactor gap} {selected : WholeClassSelectorFamily P R M base h0 A window N}
    {x : FreeBinaryShift 4}



theorem SelectedWholeClassIndex.selected_eq (cls : SelectedWholeClassIndex F selected x) :
    selected cls.val.2.1 cls.val.2.2 x cls.val.1 = some cls.data := cls.property.2.choose_spec





end

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (reference : Site 4)

theorem incomingSelectedClass_data
    (r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference) :
    (incomingSelectedClass F margin hexcl selected hvalid x reference r).data =
      selectedActualClassData F margin hexcl selected hvalid x r.1 r.2.1.val.lower r.2.2 := by
  have hs := (actual_label_has_selected_whole_class F margin hexcl selected hvalid x r.1 r.2.1.val.lower r.2.2).choose_spec.1
  exact Option.some.inj ((incomingSelectedClass F margin hexcl selected hvalid x reference r).selected_eq.symm.trans hs)

theorem incomingSelectedClass_coreVector (negative : Bool)
    (r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference) (H : HalfOpenLatticeBox 4) :
    (incomingSelectedClass F margin hexcl selected hvalid x reference r).coreVector negative H =
      let data := selectedActualClassData F margin hexcl selected hvalid x r.1 r.2.1.val.lower r.2.2
      signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells
        (runGeometryBox (r.2.1.val.lower + data.family.origin) data.template.core)) H) := by
  unfold SelectedWholeClassIndex.coreVector
  rw [incomingSelectedClass_data F margin hexcl selected hvalid x reference r]
  rfl

theorem incoming_catalogue_core_edge_current
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool) (H : HalfOpenLatticeBox 4) :
    (∑ cls ∈ incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference, cls.coreVector negative H) +
      (∑ e ∈ incomingSelectedRunEdgeCatalogue F margin hexcl selected hvalid x reference, e.ownerVector hM negative H) =
      ∑ phase : Offset R, ∑ D ∈ nearbyAssignedBoxes F x 5 reference,
        ∑ q : LocalClassIndex F x R phase reach margin D.lower,
          let data := selectedActualClassData F margin hexcl selected hvalid x phase D.lower q
          signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells
            (runGeometryBox (D.lower + data.family.origin) data.template.core)) H) +
            ∑ e : NonzeroChosenRunEdge data, data.physicalEdgeVector hM negative D.lower e.val H := by
  rw [sum_incomingSelectedClassCatalogue, sum_incomingSelectedRunEdgeCatalogue]
  rw [Fintype.sum_sigma (fun r : IncomingSelectedRunEdgeIndex F margin hexcl selected hvalid x reference =>
    (incomingSelectedRunEdge F margin hexcl selected hvalid x reference r).ownerVector hM negative H)]
  rw [← Finset.sum_add_distrib]
  have hterm (r : IncomingSelectedClassIndex (R := R) (reach := reach) F margin x reference) :
      (incomingSelectedClass F margin hexcl selected hvalid x reference r).coreVector negative H +
        (∑ e : NonzeroChosenRunEdge (selectedActualClassData F margin hexcl selected hvalid x r.1 r.2.1.val.lower r.2.2),
          (incomingSelectedRunEdge F margin hexcl selected hvalid x reference ⟨r, e⟩).ownerVector hM negative H) =
        let data := selectedActualClassData F margin hexcl selected hvalid x r.1 r.2.1.val.lower r.2.2
        signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells
          (runGeometryBox (r.2.1.val.lower + data.family.origin) data.template.core)) H) +
          ∑ e : NonzeroChosenRunEdge data, data.physicalEdgeVector hM negative r.2.1.val.lower e.val H := by
    rw [incomingSelectedClass_coreVector]
    rfl
  simp_rw [hterm]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro phase _
  rw [Fintype.sum_sigma]
  exact Finset.sum_coe_sort (nearbyAssignedBoxes F x 5 reference) (fun D =>
    ∑ q : LocalClassIndex F x R phase reach margin D.lower,
      let data := selectedActualClassData F margin hexcl selected hvalid x phase D.lower q
      signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells
        (runGeometryBox (D.lower + data.family.origin) data.template.core)) H) +
        ∑ e : NonzeroChosenRunEdge data, data.physicalEdgeVector hM negative D.lower e.val H)

end

theorem signed_tagged_incoming_request_catalogue_current
    {nearFactor gap meshBound reach margin M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (palette P : Finset (Box 4)) (a b : ℕ+) (c : Box 4 → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (hmesh : ∀ tag : MacroCoefficientCopy palette c, ∀ i, (tag.box a b i : ℕ) ≤ meshBound)
    (hscale : meshBound ≤ F.scale) (hreach : 2 * meshBound ≤ reach)
    (hexcl : ∀ (x : FreeBinaryShift 4) (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)),
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin))
    (selected : ∀ tag : MacroCoefficientCopy palette c, WholeClassSelectorFamily P (tag.box a b) M base h0 A window N)
    (hvalid : ∀ tag phase rank x p,
      WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase) phase rank x p
        (selected tag phase rank x p))
    (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ C ∈ P, ∀ i : Fin 4, (C i : ℕ) ∣ M) (reference : Site 4) :
    (∑ tag : MacroCoefficientCopy palette c,
      ((∑ r ∈ incomingCompactRequestCatalogue F margin (fun x phase => hexcl x tag phase)
        (selected tag) (hvalid tag) x reference (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale),
        (compactRequestSelectedClass (reach := reach) F margin (selected tag) x r).coreVector tag.negative (F.boxAt x reference)) +
      (∑ r ∈ incomingOriginalRunRequestCatalogue F margin (fun x phase => hexcl x tag phase)
        (selected tag) (hvalid tag) x reference (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale),
        (runRequestEquivSelectedNonzeroEdge F margin (selected tag) x (fun x phase => hexcl x tag phase)
          (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale) (hvalid tag) r).ownerVector hM tag.negative (F.boxAt x reference)))) =
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  have hcompact (tag : MacroCoefficientCopy palette c) :=
    sum_incomingCompactRequestCatalogue F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      x reference (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale)
      (fun cls => cls.coreVector tag.negative (F.boxAt x reference))
  have hrun (tag : MacroCoefficientCopy palette c) :=
    sum_incomingOriginalRunRequestCatalogue F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      x reference (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale)
      (fun e => e.ownerVector hM tag.negative (F.boxAt x reference))
  simp_rw [hcompact, hrun]
  have hclasses (tag : MacroCoefficientCopy palette c) :=
    (sum_incomingSelectedClassCatalogue F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      x reference (fun cls => cls.coreVector tag.negative (F.boxAt x reference))).symm
  have hedges (tag : MacroCoefficientCopy palette c) :=
    (sum_incomingSelectedRunEdgeCatalogue F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      x reference (fun e => e.ownerVector hM tag.negative (F.boxAt x reference))).symm
  simp_rw [hclasses, hedges, incoming_catalogue_core_edge_current]
  exact signed_tagged_selected_actual_core_edge_current F x palette P a b c hweights hmesh hscale hreach
    hexcl selected hvalid hP hMpos hM reference

end ContinuousRectangleTilings

end

/-!
# Completeness of incoming selected nonzero-edge catalogues

The source, actual phase, numerical class rank and both directed physical
owners identify each edge. Every selected edge whose real source is in
the incoming chart occurs in the finite catalogue.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (x : FreeBinaryShift 4) (reference : Site 4)

theorem exists_incomingSelectedEdge_of_actual_label
    (phase : Offset R) (source : Site 4) (D : HalfOpenLatticeBox 4)
    (hD : D ∈ nearbyAssignedBoxes F x 5 reference) (hlower : D.lower = source)
    (label : ActualOwnerJointLabel F x R phase reach margin source)
    (data : WholeClassRunTuple P R M base h0 A window N)
    (hselected : selected (relativeRunPhase R phase source) (jointLabelRankCode label.val) x source = some data)
    (edge : ChosenDirectedRunEdge data)
    (hne : (data.route edge.axis edge.active).weight edge.fromIndex edge.toIndex ≠ 0) :
    ∃ r : IncomingSelectedRunEdgeIndex F margin hexcl selected hvalid x reference,
      (incomingSelectedRunEdge F margin hexcl selected hvalid x reference r).key =
        (source, relativeRunPhase R phase source, jointLabelRankCode label.val,
          chosenDirectedEdgeDescriptor data source edge) := by
  subst source
  have hd : selectedActualClassData F margin hexcl selected hvalid x phase D.lower label = data :=
    Option.some.inj ((actual_label_has_selected_whole_class F margin hexcl selected hvalid x phase D.lower label).choose_spec.1.symm.trans hselected)
  subst data
  exact ⟨⟨⟨phase, ⟨D, hD⟩, label⟩, ⟨edge, hne⟩⟩, rfl⟩

theorem mem_incomingSelectedRunEdgeCatalogue_iff (e : SelectedNonzeroRunEdgeIndex F selected x) :
    e ∈ incomingSelectedRunEdgeCatalogue F margin hexcl selected hvalid x reference ↔
      F.boxAt x e.source ∈ nearbyAssignedBoxes F x 5 reference := by
  constructor
  · intro he
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp he
    change F.boxAt x r.1.2.1.val.lower ∈ nearbyAssignedBoxes F x 5 reference
    rw [nearbyAssignedBoxes_lower_reference F x 5 reference r.1.2.1.property]
    exact r.1.2.1.property
  · intro hsource
    have hv := hvalid e.phase e.rank x e.source
    rw [e.selected_eq] at hv
    obtain ⟨phase, label, hp, hr, _⟩ := hv.1.1
    have hphase := hp.trans hv.2.1
    have hrank := hr.trans hv.2.2
    have hs : selected (relativeRunPhase R phase e.source) (jointLabelRankCode label.val) x e.source = some e.data := by
      rw [hphase, hrank]
      exact e.selected_eq
    obtain ⟨r, hkey⟩ := exists_incomingSelectedEdge_of_actual_label F margin hexcl selected hvalid x reference
      phase e.source (F.boxAt x e.source) hsource e.canonical label e.data hs e.edge e.nonzero
    rw [hphase, hrank] at hkey
    have he : incomingSelectedRunEdge F margin hexcl selected hvalid x reference r = e :=
      SelectedNonzeroRunEdgeIndex.key_injective hkey
    exact Finset.mem_image.mpr ⟨r, Finset.mem_univ _, he⟩

end

end ContinuousRectangleTilings

end

/-!
# Actual request vectors equal their source-relative targets

Both request equivalences preserve the literal signed physical vector.
The exact relative target therefore returns that vector after translating
back from the real request anchor.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (x : FreeBinaryShift 4)

theorem compact_request_vector_eq_target (negative : Bool)
    (r : ChosenCompactRequestIndex (reach := reach) F margin selected x) (H : HalfOpenLatticeBox 4) :
    (compactRequestSelectedClass (reach := reach) F margin selected x r).coreVector negative H =
      chargeShift P r.1 (compactCodeTarget F selected negative x r.1 r.2.val (H.translate (-r.1))) := by
  let c := chosenCompactCoordinates (reach := reach) F margin selected x r
  let cls := compactRequestSelectedClass (reach := reach) F margin selected x r
  have hc := chosenCompactCoordinates_spec (reach := reach) F margin selected x r
  have hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) = some cls.data := cls.selected_eq
  have hcore : c.IsChosenCompactCore (some cls.data) := by
    have h := hc.2
    rw [hs] at h
    exact h
  have h := normalized_actual_core_eq_compactCodeTarget F selected negative x r.1 r.2.val c cls.data hc.1 hs hcore (H.translate (-r.1))
  simp only [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero] at h
  have ht := congrArg (chargeShift P r.1) h
  rw [chargeShift_add, add_neg_cancel, chargeShift_zero] at ht
  exact ht

theorem RunCandidateCoordinates.matches_selected_edge_of_descriptor
    (c : RunCandidateCoordinates R) (data : WholeClassRunTuple P R M base h0 A window N)
    (hactive : c.IsChosenActiveEdge (some data)) (e : ChosenDirectedRunEdge data)
    (p : Site 4) (hk : c.kind = e.axis.succ)
    (hf : ((data.route e.axis e.active).owner e.fromIndex).translate (p + c.source.lower) = c.fromOwner.translate p)
    (ht : ((data.route e.axis e.active).owner e.toIndex).translate (p + c.source.lower) = c.toOwner.translate p)
    (hn : (data.route e.axis e.active).weight e.fromIndex e.toIndex ≠ 0) :
    c.MatchesSelectedEdge data e := by
  refine ⟨hk, ?_, ?_, hn, ?_⟩
  · apply HalfOpenLatticeBox.translate_injective p
    change (((data.route e.axis e.active).owner e.fromIndex).translate c.source.lower).translate p = c.fromOwner.translate p
    rw [HalfOpenLatticeBox.translate_add]
    exact hf
  · apply HalfOpenLatticeBox.translate_injective p
    change (((data.route e.axis e.active).owner e.toIndex).translate c.source.lower).translate p = c.toOwner.translate p
    rw [HalfOpenLatticeBox.translate_add]
    exact ht
  · obtain ⟨_, _, i, _, _, _, hki, _, _, _, hneg⟩ := hactive
    have hi : i = e.axis := by
      apply Fin.ext
      have he := congrArg Fin.val (hki.symm.trans hk)
      change i.val + 1 = e.axis.val + 1 at he
      omega
    simpa only [hi] using hneg

theorem run_request_equiv_represents {meshBound : ℕ}
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x) :
    ActiveRunRequestRepresentsEdge F margin selected x r
      (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r) :=
  (activeRequest_has_selected_nonzero_edge F margin selected x hexcl hvalid r).choose_spec

theorem original_request_vector_eq_target {meshBound : ℕ}
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x) (H : HalfOpenLatticeBox 4) :
    (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r).ownerVector hM negative H =
      chargeShift P r.1 (originalRunCodeTarget selected hM negative x r.1 r.2.val (H.translate (-r.1))) := by
  let e := runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r
  obtain ⟨c, hd, hsource, hphase, hrank, hdesc⟩ :=
    run_request_equiv_represents F margin selected x hexcl hmesh hreach hscale hvalid r
  have hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) = some e.data := by
    rw [← hsource, ← hphase, ← hrank]
    exact e.selected_eq
  have hactive : c.IsChosenActiveEdge (some e.data) := by
    obtain ⟨_, c', hd', ha⟩ := (mem_chosenActiveRunRequests_iff F margin selected x r.1 r.2.val).mp r.2.property
    have hec : c' = c := Option.some.inj (hd'.symm.trans hd)
    subst c'
    rw [hs] at ha
    exact ha
  have hreal : e.data.IsRealized F margin hexcl x (r.1 + c.source.lower) := by
    have hv := hvalid e.phase e.rank x e.source
    rw [e.selected_eq] at hv
    rw [← hsource]
    exact hv.1
  have hmatch : c.MatchesSelectedEdge e.data e.edge := by
    apply c.matches_selected_edge_of_descriptor e.data hactive e.edge r.1
    · exact (congrArg Prod.fst hdesc).symm
    · rw [← hsource]
      exact congrArg (fun k => k.2.1) hdesc
    · rw [← hsource]
      exact congrArg (fun k => k.2.2) hdesc
    · exact e.nonzero
  have hn := normalized_actual_edge_eq_relativeOriginalRunTarget F margin hexcl hM negative x r.1 c e.data
    hreal hactive e.edge hmatch (H.translate (-r.1))
  dsimp only at hn
  rw [RelativeRunRouting.routing_weight] at hn
  simp only [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero] at hn
  have ht := congrArg (chargeShift P r.1) hn
  rw [chargeShift_add, add_neg_cancel, chargeShift_zero] at ht
  simp only [originalRunCodeTarget, hd, hs]
  rw [← ht]
  unfold SelectedNonzeroRunEdgeIndex.ownerVector WholeClassRunTuple.physicalEdgeVector
  rw [hsource]

end

end ContinuousRectangleTilings

end

/-!
# Finite windows for every nonzero actual request contribution

Compact support is derived from its real lower-corner owner and bounded
core sides. Original-run support is derived from its actual negative
face owner and both neighboring coarse boxes. No placement certificate
or assumed request-neighborhood bound is used.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



theorem mem_requestsOnAnchors {d : ℕ} (requests : Site d → Finset ℕ) (anchors : Finset (Site d))
    (r : Σ p : Site d, ↥(requests p)) : r ∈ requestsOnAnchors requests anchors ↔ r.1 ∈ anchors := by
  constructor
  · intro hr
    obtain ⟨p, hp, hcode⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨code, _, he⟩ := Finset.mem_image.mp hcode
    exact congrArg Sigma.fst he ▸ hp
  · intro hr
    exact Finset.mem_biUnion.mpr ⟨r.1, hr, Finset.mem_image.mpr ⟨r.2, Finset.mem_attach _ _, rfl⟩⟩

theorem sum_requestsOnAnchors {d : ℕ} {G : Type*} [AddCommMonoid G]
    (requests : Site d → Finset ℕ) (anchors : Finset (Site d))
    (f : (Σ p : Site d, ↥(requests p)) → G) :
    (∑ r ∈ requestsOnAnchors requests anchors, f r) =
      ∑ p ∈ anchors, ∑ code : ↥(requests p), f ⟨p, code⟩ := by
  unfold requestsOnAnchors
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_image]
    · congr 1
    · intro a _ b _ he
      exact Sigma.mk.inj_iff.mp he |>.2.eq
  · intro p hp q hq hpq
    apply Finset.disjoint_left.mpr
    intro r hrp hrq
    obtain ⟨a, _, hea⟩ := Finset.mem_image.mp hrp
    obtain ⟨b, _, heb⟩ := Finset.mem_image.mp hrq
    exact hpq (congrArg Sigma.fst (hea.trans heb.symm))



theorem mem_actualRequestOwnerWindow {nearFactor gap : ℕ} (F : RegulatedFaceFamily 4 nearFactor gap)
    (reference p : Site 4) : p ∈ actualRequestOwnerWindow F reference ↔ CoordinateDistLE (14 * F.scale) p reference := by
  constructor
  · intro hp
    obtain ⟨delta, hd, rfl⟩ := Finset.mem_image.mp hp
    intro i
    simpa only [Pi.add_apply, add_sub_cancel_left] using (mem_latticeCube delta).mp hd i
  · intro hp
    exact Finset.mem_image.mpr ⟨p - reference, (coordinateDistLE_iff_sub_mem_cube p reference).mp hp, by abel⟩

section

variable {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N) (x : FreeBinaryShift 4)

theorem compact_request_anchor_in_ownerWindow (negative : Bool)
    (hsize : 3 * F.scale + (base + M + h0) ≤ 11 * F.scale)
    (r : ChosenCompactRequestIndex (reach := reach) F margin selected x) (reference : Site 4)
    (hne : (compactRequestSelectedClass (reach := reach) F margin selected x r).coreVector negative (F.boxAt x reference) ≠ 0) :
    r.1 ∈ actualRequestOwnerWindow F reference := by
  let c := chosenCompactCoordinates (reach := reach) F margin selected x r
  let cls := compactRequestSelectedClass (reach := reach) F margin selected x r
  have hc := chosenCompactCoordinates_spec (reach := reach) F margin selected x r
  have hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) = some cls.data := cls.selected_eq
  have hcore : c.IsChosenCompactCore (some cls.data) := by
    have h := hc.2
    rw [hs] at h
    exact h
  let U := runGeometryCells (runGeometryBox (r.1 + c.source.lower + cls.data.family.origin) cls.data.template.core)
  have hfragment : (actualCarrierFragment F x U (F.boxAt x reference)).Nonempty := by
    by_contra hn
    have hz : actualCarrierFragment F x U (F.boxAt x reference) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    apply hne
    change signedRunTransfer negative (finiteRegionCharge P (actualCarrierFragment F x U (F.boxAt x reference))) = 0
    rw [hz]
    cases negative <;> simp [finiteRegionCharge, signedRunTransfer]
  obtain ⟨z, hz⟩ := hfragment
  have hzU := (Finset.mem_filter.mp hz).1
  have hzOwner := (Finset.mem_filter.mp hz).2
  have himage := relativeCompactCoreRegion_atAnchor c cls.data r.1
  have hzimage : z ∈ (relativeCompactCoreRegion c cls.data).image (fun z => r.1 + z) := by
    rw [himage]
    exact hzU
  obtain ⟨w, hw, hzw⟩ := Finset.mem_image.mp hzimage
  have hcandidate := (mem_chosenCompactCoreRequests_iff F margin selected x r.1 r.2.val).mp r.2.property |>.1
  have hwbound := relativeCompactCoreRegion_bound F x margin r.1 c cls.data hcandidate hc.1 hcore w hw
  have hnear : CoordinateDistLE (11 * F.scale) z r.1 := by
    rw [← hzw]
    intro i
    have hb := (mem_latticeCube w).mp hwbound i
    have hsZ : (3 * F.scale + (base + M + h0) : ℕ) ≤ (11 * F.scale : ℤ) := by exact_mod_cast hsize
    simpa only [Pi.add_apply, add_sub_cancel_left] using hb.trans hsZ
  have hzref : z ∈ (F.boxAt x reference).cells := hzOwner ▸ F.boxAt_contains x z
  have hdist := hnear.symm.triangle (actual_coarse_site_near_reference F x reference hzref)
  apply (mem_actualRequestOwnerWindow F reference r.1).mpr
  exact hdist.mono (by omega)

theorem original_request_anchor_in_ownerWindow {meshBound : ℕ}
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x) (reference : Site 4)
    (hne : (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r).ownerVector hM negative (F.boxAt x reference) ≠ 0) :
    r.1 ∈ actualRequestOwnerWindow F reference := by
  let e := runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r
  obtain ⟨c, hd, hsource, _, _, hdesc⟩ :=
    run_request_equiv_represents F margin selected x hexcl hmesh hreach hscale hvalid r
  obtain ⟨hcan, c', hd', ha⟩ := (mem_chosenActiveRunRequests_iff F margin selected x r.1 r.2.val).mp r.2.property
  have hec : c' = c := Option.some.inj (hd'.symm.trans hd)
  subst c'
  cases hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) with
  | none => simp only [hs, RunCandidateCoordinates.IsChosenActiveEdge] at ha
  | some data =>
    rw [hs] at ha
    obtain ⟨_, _, i, _, _, _, _, _, _, _, hnegative⟩ := ha
    have hD := decoded_candidate_fromOwner_is_assigned F x R margin r.1 hcan hd
    have hE := decoded_candidate_toOwner_is_assigned F x R margin r.1 hcan hd
    have hnphysical : NegativeOwnerAtZero i ((c.fromOwner.translate r.1).translate (-r.1))
        ((c.toOwner.translate r.1).translate (-r.1)) := by
      simpa only [HalfOpenLatticeBox.translate_neg_cancel] using hnegative
    have howners := negative_owner_face_owners_in_chart_three F x r.1 hD hE hnphysical
    have htarget : F.boxAt x reference = c.fromOwner.translate r.1 ∨ F.boxAt x reference = c.toOwner.translate r.1 := by
      by_contra hnot
      have hf := congrArg (fun k => k.2.1) hdesc
      have ht := congrArg (fun k => k.2.2) hdesc
      change ((e.data.route e.edge.axis e.edge.active).owner e.edge.fromIndex).translate e.source = c.fromOwner.translate r.1 at hf
      change ((e.data.route e.edge.axis e.edge.active).owner e.edge.toIndex).translate e.source = c.toOwner.translate r.1 at ht
      have hnf : F.boxAt x reference ≠ c.fromOwner.translate r.1 := fun h => hnot (Or.inl h)
      have hnt : F.boxAt x reference ≠ c.toOwner.translate r.1 := fun h => hnot (Or.inr h)
      apply hne
      change e.ownerVector hM negative (F.boxAt x reference) = 0
      simp only [SelectedNonzeroRunEdgeIndex.ownerVector, WholeClassRunTuple.physicalEdgeVector, faceOwnerCharge,
        hf, ht, if_neg hnf, if_neg hnt, add_zero]
    have hmember : F.boxAt x reference ∈ nearbyAssignedBoxes F x 3 r.1 := by
      rcases htarget with h | h
      · exact h ▸ howners.1
      · exact h ▸ howners.2
    obtain ⟨z, hz, hznear⟩ := nearbyAssignedBoxes_site_witness F x 3 r.1 hmember
    have hzref : z ∈ (F.boxAt x reference).cells := hz ▸ F.boxAt_contains x z
    have hdist := hznear.symm.triangle (actual_coarse_site_near_reference F x reference hzref)
    apply (mem_actualRequestOwnerWindow F reference r.1).mpr
    exact hdist.mono (by omega)

end

end ContinuousRectangleTilings

end

/-!
# Complete actual request fields give the literal owner balance

Every nonzero contribution is both in the actual incoming catalogue and
in the proved fourteen-scale owner window. Consequently the complete
request field in that window has exactly the signed macrocurrent charge.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem mem_map_equiv_symm_iff {α β : Type*} (e : α ≃ β) (S : Finset β) (a : α) :
    a ∈ S.map e.symm.toEmbedding ↔ e a ∈ S := by
  constructor
  · intro ha
    obtain ⟨b, hb, he⟩ := Finset.mem_map.mp ha
    have hh := congrArg e he
    simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply] at hh
    exact hh ▸ hb
  · intro ha
    exact Finset.mem_map.mpr ⟨e a, ha, e.symm_apply_apply a⟩

theorem sum_eq_of_same_nonzero_members {α G : Type*} [AddCommMonoid G]
    (S T : Finset α) (f : α → G) (h : ∀ a, f a ≠ 0 → (a ∈ S ↔ a ∈ T)) :
    (∑ a ∈ S, f a) = ∑ a ∈ T, f a := by
  have hf : S.filter (fun a => f a ≠ 0) = T.filter (fun a => f a ≠ 0) := by
    ext a
    simp only [Finset.mem_filter]
    by_cases ha : f a = 0
    · simp only [ha, ne_eq, not_true_eq_false, and_false]
    · exact and_congr (h a ha) Iff.rfl
  calc
    _ = ∑ a ∈ S.filter (fun a => f a ≠ 0), f a :=
      (Finset.sum_filter_of_ne (fun _ _ hn => hn)).symm
    _ = ∑ a ∈ T.filter (fun a => f a ≠ 0), f a := by rw [hf]
    _ = _ := Finset.sum_filter_of_ne (fun _ _ hn => hn)

section

variable {nearFactor gap meshBound reach : ℕ} {P : Finset (Box 4)} {R : Box 4}
    {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
    (hmesh : ∀ j, (R j : ℕ) ≤ meshBound) (hreach : 2 * meshBound ≤ reach)
    (hscale : ∀ j, (R j : ℕ) ≤ F.scale)
    (x : FreeBinaryShift 4) (reference : Site 4)

theorem compact_request_nonzero_incomingCatalogue (negative : Bool)
    (href : (F.boxAt x reference).lower = reference)
    (r : ChosenCompactRequestIndex (reach := reach) F margin selected x)
    (hne : (compactRequestSelectedClass (reach := reach) F margin selected x r).coreVector negative (F.boxAt x reference) ≠ 0) :
    r ∈ incomingCompactRequestCatalogue F margin hexcl selected hvalid x reference hmesh hreach hscale := by
  let cls := compactRequestSelectedClass (reach := reach) F margin selected x r
  have hv := hvalid cls.val.2.1 cls.val.2.2 x cls.val.1
  rw [cls.selected_eq] at hv
  have hsource : F.boxAt x cls.val.1 ∈ nearbyAssignedBoxes F x 5 reference := by
    by_contra hs
    have hz := cls.data.core_vector_eq_zero_of_source_outside_chart F margin hexcl x cls.val.1 hv.1 hscale reference href hs
    apply hne
    change signedRunTransfer negative (actualCarrierVector F x P (runGeometryCells
      (runGeometryBox (cls.val.1 + cls.data.family.origin) cls.data.template.core)) (F.boxAt x reference)) = 0
    rw [hz]
    cases negative <;> simp [signedRunTransfer]
  apply (mem_map_equiv_symm_iff (compactRequestEquivSelectedClass F margin selected x hexcl hmesh hreach hscale hvalid)
    (incomingSelectedClassCatalogue F margin hexcl selected hvalid x reference) r).mpr
  exact (mem_incomingSelectedClassCatalogue_iff F margin hexcl selected hvalid x reference cls).mpr hsource

theorem original_request_nonzero_incomingCatalogue
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (href : (F.boxAt x reference).lower = reference)
    (r : ChosenOriginalRunRequestIndex (reach := reach) F margin selected x)
    (hne : (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r).ownerVector hM negative (F.boxAt x reference) ≠ 0) :
    r ∈ incomingOriginalRunRequestCatalogue F margin hexcl selected hvalid x reference hmesh hreach hscale := by
  let e := runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r
  have hv := hvalid e.phase e.rank x e.source
  rw [e.selected_eq] at hv
  have hsource : F.boxAt x e.source ∈ nearbyAssignedBoxes F x 5 reference := by
    by_contra hs
    exact hne (e.data.edge_vector_eq_zero_of_source_outside_chart F margin hexcl x e.source hv.1 hmesh hreach hscale hM negative e.edge reference href hs)
  apply (mem_map_equiv_symm_iff (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid)
    (incomingSelectedRunEdgeCatalogue F margin hexcl selected hvalid x reference) r).mpr
  exact (mem_incomingSelectedRunEdgeCatalogue_iff F margin hexcl selected hvalid x reference e).mpr hsource

theorem compact_window_current (negative : Bool)
    (href : (F.boxAt x reference).lower = reference)
    (hsize : 3 * F.scale + (base + M + h0) ≤ 11 * F.scale) :
    (∑ r ∈ requestsOnAnchors (chosenCompactCoreRequests (reach := reach) F margin selected x) (actualRequestOwnerWindow F reference),
      (compactRequestSelectedClass (reach := reach) F margin selected x r).coreVector negative (F.boxAt x reference)) =
      ∑ r ∈ incomingCompactRequestCatalogue F margin hexcl selected hvalid x reference hmesh hreach hscale,
        (compactRequestSelectedClass (reach := reach) F margin selected x r).coreVector negative (F.boxAt x reference) := by
  apply sum_eq_of_same_nonzero_members
  intro r hn
  have hw := compact_request_anchor_in_ownerWindow F margin selected x negative hsize r reference hn
  have hi := compact_request_nonzero_incomingCatalogue F margin hexcl selected hvalid hmesh hreach hscale x reference negative href r hn
  exact iff_of_true ((mem_requestsOnAnchors _ _ r).mpr hw) hi

theorem original_window_current (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : Bool)
    (href : (F.boxAt x reference).lower = reference) :
    (∑ r ∈ requestsOnAnchors (chosenActiveRunRequests (reach := reach) F margin selected x) (actualRequestOwnerWindow F reference),
      (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r).ownerVector hM negative (F.boxAt x reference)) =
      ∑ r ∈ incomingOriginalRunRequestCatalogue F margin hexcl selected hvalid x reference hmesh hreach hscale,
        (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r).ownerVector hM negative (F.boxAt x reference) := by
  apply sum_eq_of_same_nonzero_members
  intro r hn
  have hw := original_request_anchor_in_ownerWindow F margin selected x hexcl hmesh hreach hscale hvalid hM negative r reference hn
  have hi := original_request_nonzero_incomingCatalogue F margin hexcl selected hvalid hmesh hreach hscale x reference hM negative href r hn
  exact iff_of_true ((mem_requestsOnAnchors _ _ r).mpr hw) hi

theorem window_source_target_current (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M)
    (negative : Bool) (anchors : Finset (Site 4)) (H : HalfOpenLatticeBox 4) :
    (∑ p ∈ anchors, chargeShift P p
      (compactSourceTarget (reach := reach) F margin selected negative x p (H.translate (-p)) +
        originalRunSourceTarget (reach := reach) F margin selected hM negative x p (H.translate (-p)))) =
      (∑ r ∈ requestsOnAnchors (chosenCompactCoreRequests (reach := reach) F margin selected x) anchors,
        (compactRequestSelectedClass (reach := reach) F margin selected x r).coreVector negative H) +
      (∑ r ∈ requestsOnAnchors (chosenActiveRunRequests (reach := reach) F margin selected x) anchors,
        (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid r).ownerVector hM negative H) := by
  have hc (p : Site 4) :
      (∑ code : ↥(chosenCompactCoreRequests (reach := reach) F margin selected x p),
        (compactRequestSelectedClass (reach := reach) F margin selected x ⟨p, code⟩).coreVector negative H) =
      chargeShift P p (compactSourceTarget (reach := reach) F margin selected negative x p (H.translate (-p))) := by
    calc
      _ = ∑ code : ↥(chosenCompactCoreRequests (reach := reach) F margin selected x p),
          chargeShift P p (compactCodeTarget F selected negative x p code.val (H.translate (-p))) := by
        apply Finset.sum_congr rfl
        intro code _
        exact compact_request_vector_eq_target F margin selected x negative ⟨p, code⟩ H
      _ = ∑ code ∈ chosenCompactCoreRequests (reach := reach) F margin selected x p,
          chargeShift P p (compactCodeTarget F selected negative x p code (H.translate (-p))) :=
        Finset.sum_coe_sort _ (fun code => chargeShift P p (compactCodeTarget F selected negative x p code (H.translate (-p))))
      _ = _ := by simp only [compactSourceTarget, map_sum]
  have hr (p : Site 4) :
      (∑ code : ↥(chosenActiveRunRequests (reach := reach) F margin selected x p),
        (runRequestEquivSelectedNonzeroEdge F margin selected x hexcl hmesh hreach hscale hvalid ⟨p, code⟩).ownerVector hM negative H) =
      chargeShift P p (originalRunSourceTarget (reach := reach) F margin selected hM negative x p (H.translate (-p))) := by
    calc
      _ = ∑ code : ↥(chosenActiveRunRequests (reach := reach) F margin selected x p),
          chargeShift P p (originalRunCodeTarget selected hM negative x p code.val (H.translate (-p))) := by
        apply Finset.sum_congr rfl
        intro code _
        exact original_request_vector_eq_target F margin selected x hexcl hmesh hreach hscale hvalid hM negative ⟨p, code⟩ H
      _ = ∑ code ∈ chosenActiveRunRequests (reach := reach) F margin selected x p,
          chargeShift P p (originalRunCodeTarget selected hM negative x p code (H.translate (-p))) :=
        Finset.sum_coe_sort _ (fun code => chargeShift P p (originalRunCodeTarget selected hM negative x p code (H.translate (-p))))
      _ = _ := by simp only [originalRunSourceTarget, map_sum]
  rw [sum_requestsOnAnchors, sum_requestsOnAnchors, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [hc, hr, map_add]

end

/-- The complete, finite-key source target has the original owner charge.
Its sum uses every actual active request in the proved owner window. -/
theorem tagged_actual_source_target_owner_balance
    {nearFactor gap meshBound reach margin M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (palette P : Finset (Box 4)) (a b : ℕ+) (c : Box 4 → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (hmesh : ∀ tag : MacroCoefficientCopy palette c, ∀ i, (tag.box a b i : ℕ) ≤ meshBound)
    (hscale : meshBound ≤ F.scale) (hreach : 2 * meshBound ≤ reach)
    (hexcl : ∀ (x : FreeBinaryShift 4) (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)),
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin))
    (selected : ∀ tag : MacroCoefficientCopy palette c, WholeClassSelectorFamily P (tag.box a b) M base h0 A window N)
    (hvalid : ∀ tag phase rank x p,
      WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase) phase rank x p
        (selected tag phase rank x p))
    (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ C ∈ P, ∀ i : Fin 4, (C i : ℕ) ∣ M) (reference : Site 4)
    (href : (F.boxAt x reference).lower = reference)
    (hsize : 3 * F.scale + (base + M + h0) ≤ 11 * F.scale) :
    (∑ p ∈ actualRequestOwnerWindow F reference, chargeShift P p
      (taggedActualSourceTarget (reach := reach) F (fun tag : MacroCoefficientCopy palette c => tag.box a b)
        selected margin hM MacroCoefficientCopy.negative x p ((F.boxAt x reference).translate (-p)))) =
      finiteRegionCharge P (runGeometryCells (F.boxAt x reference)) := by
  unfold taggedActualSourceTarget
  simp only [map_sum]
  rw [Finset.sum_comm]
  have hwindow (tag : MacroCoefficientCopy palette c) :=
    window_source_target_current F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale) x hM tag.negative
      (actualRequestOwnerWindow F reference) (F.boxAt x reference)
  simp_rw [hwindow]
  have hc (tag : MacroCoefficientCopy palette c) :=
    compact_window_current F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale) x reference tag.negative href hsize
  have hr (tag : MacroCoefficientCopy palette c) :=
    original_window_current F margin (fun x phase => hexcl x tag phase) (selected tag) (hvalid tag)
      (hmesh tag) hreach (fun i => (hmesh tag i).trans hscale) x reference hM tag.negative href
  simp_rw [hc, hr]
  exact signed_tagged_incoming_request_catalogue_current F x palette P a b c hweights hmesh hscale hreach
    hexcl selected hvalid hP hMpos hM reference

end ContinuousRectangleTilings

end

/-!
# Actual tagged source targets imply the complete positive-family balance

The canonical lower-corner reference is used only to apply the proved
macrocurrent identity. Real finite support transports its sum to any
reference of the same actual coarse owner. The family owner-vector
premise of the final assembly is therefore a conclusion.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem positive_family_vector_nonzero_witness
    {nearFactor gap regionWindow extent pitch clearance : ℕ} {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (x : FreeBinaryShift 4) (p owner : Site 4)
    (hne : actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner) ≠ 0) :
    ∃ z, z ∈ (family x p).positiveRegion.atAnchor p ∧ z ∈ (F.boxAt x owner).cells := by
  have hfragment : (actualCarrierFragment F x ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner)).Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    exact hne (by simp only [actualCarrierVector, he, finiteRegionCharge, Finset.sum_empty])
  obtain ⟨z, hz⟩ := hfragment
  have h := Finset.mem_filter.mp hz
  exact ⟨z, h.1, h.2 ▸ F.boxAt_contains x z⟩

theorem positive_family_vector_sum_eq_actualWindow
    {nearFactor gap regionWindow extent pitch clearance : ℕ} {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (hwindow : regionWindow ≤ 11 * F.scale)
    (x : FreeBinaryShift 4) (owner reference : Site 4) (he : F.boxAt x reference = F.boxAt x owner) :
    (∑ p ∈ positiveFamilyOwnerSources F family 11 x owner,
      actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner)) =
      ∑ p ∈ actualRequestOwnerWindow F reference,
        actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner) := by
  apply sum_eq_of_same_nonzero_members
  intro p hn
  obtain ⟨z, hz, hzo⟩ := positive_family_vector_nonzero_witness F family x p owner hn
  have howner := positive_family_contributing_source F family hwindow hz hzo
  have hzref : z ∈ (F.boxAt x reference).cells := he.symm ▸ hzo
  have href := positive_family_contributing_source F family hwindow hz hzref
  have hnear := ((mem_positiveFamilyOwnerSources F family 11 x reference p).mp href).1
  have hmem : p ∈ actualRequestOwnerWindow F reference :=
    (mem_actualRequestOwnerWindow F reference p).mpr hnear
  exact iff_of_true howner hmem

theorem actual_family_vector_eq_shift_sourceTarget
    {nearFactor gap regionWindow extent pitch clearance : ℕ} {P : Finset (Box 4)} {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (target : FreeBinaryShift 4 → Site 4 → HalfOpenLatticeBox 4 → RectangleChargeRing P)
    (hcurrent : ∀ x p H, (family x p).positiveRegion.normalizedVector F x p H = target x p H)
    (x : FreeBinaryShift 4) (p : Site 4) (H : HalfOpenLatticeBox 4) :
    actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) H =
      chargeShift P p (target x p (H.translate (-p))) := by
  have h := hcurrent x p (H.translate (-p))
  change chargeShift P (-p) (actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p)
    ((H.translate (-p)).translate p)) = _ at h
  simp only [HalfOpenLatticeBox.translate_add, add_neg_cancel, HalfOpenLatticeBox.translate_zero] at h
  have ht := congrArg (chargeShift P p) h
  rw [chargeShift_add, add_neg_cancel, chargeShift_zero] at ht
  exact ht

/-- Every protected family representing the actual complete source target
has the required literal positive union charge at every coarse owner. -/
theorem protected_family_balance_of_actual_tagged_current
    {nearFactor gap meshBound reach margin M base h0 A window N regionWindow extent pitch clearance : ℕ}
    {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (palette P : Finset (Box 4)) (a b : ℕ+) (c : Box 4 → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (hmesh : ∀ tag : MacroCoefficientCopy palette c, ∀ i, (tag.box a b i : ℕ) ≤ meshBound)
    (hscale : meshBound ≤ F.scale) (hreach : 2 * meshBound ≤ reach)
    (hexcl : ∀ (x : FreeBinaryShift 4) (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)),
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin))
    (selected : ∀ tag : MacroCoefficientCopy palette c, WholeClassSelectorFamily P (tag.box a b) M base h0 A window N)
    (hvalid : ∀ tag phase rank x p,
      WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase) phase rank x p
        (selected tag phase rank x p))
    (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ C ∈ P, ∀ i : Fin 4, (C i : ℕ) ∣ M)
    (hsize : 3 * F.scale + (base + M + h0) ≤ 11 * F.scale)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (hwindow : regionWindow ≤ 11 * F.scale)
    (hcurrent : ∀ x p H, (family x p).positiveRegion.normalizedVector F x p H =
      taggedActualSourceTarget (reach := reach) F (fun tag : MacroCoefficientCopy palette c => tag.box a b)
        selected margin hM MacroCoefficientCopy.negative x p H)
    (x : FreeBinaryShift 4) (owner : Site 4) :
    (∑ p ∈ positiveFamilyOwnerSources F family 11 x owner,
      actualCarrierVector F x P ((family x p).positiveRegion.atAnchor p) (F.boxAt x owner)) =
        finiteRegionCharge P (F.boxAt x owner).finsetCells := by
  let reference := (F.boxAt x owner).lower
  have he : F.boxAt x reference = F.boxAt x owner := assignedBox_lower_reference F x ⟨owner, rfl⟩
  have href : (F.boxAt x reference).lower = reference := congrArg HalfOpenLatticeBox.lower he
  rw [positive_family_vector_sum_eq_actualWindow F family hwindow x owner reference he]
  simp_rw [actual_family_vector_eq_shift_sourceTarget F family _ hcurrent]
  rw [← he]
  have h := tagged_actual_source_target_owner_balance F x palette P a b c hweights hmesh hscale hreach
    hexcl selected hvalid hP hMpos hM reference href hsize
  simpa only [runGeometryCells_eq_finsetCells_palette] using h

end ContinuousRectangleTilings

end

/-!
# Assembly from families representing the actual tagged source current

The literal owner balance is derived from all actual compact and run
requests. Only physical family geometry and its exact source-current
readback remain in this interface; no residual-charge certificate or
independent owner-balance premise is supplied.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem RegulatedFaceFamily.hasContinuousTiling_of_actual_tagged_family
    {nearFactor gap meshBound reach margin M base h0 A window N regionWindow extent colors pitch clearance terminal g0 B0 G L B : ℕ}
    {movie : Fin 4}
    (F : RegulatedFaceFamily 4 nearFactor gap)
    (palette P : Finset (Box 4)) (a b : ℕ+) (c : Box 4 → ℤ)
    (hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
      (c R * macroVariantWeight e) * (volume (expandedBox a b R e) : ℤ)) = 1)
    (hmesh : ∀ tag : MacroCoefficientCopy palette c, ∀ i, (tag.box a b i : ℕ) ≤ meshBound)
    (hscale : meshBound ≤ F.scale) (hreach : 2 * meshBound ≤ reach)
    (hexcl : ∀ (x : FreeBinaryShift 4) (tag : MacroCoefficientCopy palette c) (phase : Offset (tag.box a b)),
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box a b) phase reach margin))
    (selected : ∀ tag : MacroCoefficientCopy palette c, WholeClassSelectorFamily P (tag.box a b) M base h0 A window N)
    (hvalid : ∀ tag phase rank x p,
      WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase) phase rank x p
        (selected tag phase rank x p))
    (hP : TwoAxisCondition P) (hMpos : 0 < M)
    (hM : ∀ C ∈ P, ∀ i : Fin 4, (C i : ℕ) ∣ M)
    (hcoreSize : 3 * F.scale + (base + M + h0) ≤ 11 * F.scale)
    (family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (hwindow : regionWindow ≤ 11 * F.scale)
    (hreal : ∀ x p U, U ∈ (family x p).packets → ∀ i,
      p i + U.center i ∈ actualEndpointLevels F x 8 p i)
    (hproper : ∀ x p U, U ∈ (family x p).packets → U.kind.IsProper)
    (hslots : ∀ x p U, U ∈ (family x p).packets → ∃ color < colors, U.slot = 3 * color + 1)
    (hindices : ∀ x p q U V, U ∈ (family x p).packets → V ∈ (family x q).packets →
      (p, U) ≠ (q, V) → CoordinateDistLE (24 * F.scale) q p → U.slot ≠ V.slot)
    (hinternal : ∀ x p U, U ∈ (family x p).packets → G ≤ U.internal_margin)
    (hfactor : 40 ≤ nearFactor)
    (hclear : extent + G ≤ clearance) (hguard : G ≤ pitch)
    (hbudget : extent + G + 2 * paletteTubeRadius colors (3 * pitch) clearance ≤ gap)
    (hcanonical : ∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p)
    (hcount : ∀ x p, (family x p).carrierCount ≤ B)
    (hlocal : ∀ p, IsLocallyConstant (fun x => family x p))
    (hshift : ∀ g x p, family (shiftFree g x) (g + p) = family x p)
    (hphysical : ∀ x p, (family x p).PhysicalDirectional F x p terminal g0 B0 G)
    (hcurrent : ∀ x p H, (family x p).positiveRegion.normalizedVector F x p H =
      taggedActualSourceTarget (reach := reach) F (fun tag : MacroCoefficientCopy palette c => tag.box a b)
        selected margin hM MacroCoefficientCopy.negative x p H)
    (filler : DirectionalFillerAt P terminal movie g0 (actualCoarseChartBound 4 14 * B) B0 G L)
    (hsize : L ≤ gap) : HasContinuousTiling P := by
  have hadmissible := physicalDirectional_owner_packet_fragments F family hwindow hreal hphysical
  have hvector := protected_family_balance_of_actual_tagged_current F palette P a b c hweights hmesh hscale hreach
    hexcl selected hvalid hP hMpos hM hcoreSize family hwindow hcurrent
  exact F.hasContinuousTiling_of_protected_family family hwindow hreal hproper hslots hindices hinternal
    hfactor hclear hguard hbudget hcanonical hcount hlocal hshift hadmissible hvector filler hsize

end ContinuousRectangleTilings

end

/-!
# Actual signed compact sources produce positive normalized families

The inverse components, atomic strata, private core placements and all
literal positive corrections are constructed from the actual source
atlas and joint request colors. All finite count constants precede the
guard, coarse geometry and physical positions.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_normalized_actual_signed_compact_family
    {P : Finset (Box 4)} (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (terminal g0 a : ℕ) (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ depth bound collar K : ℕ, a ≤ depth ∧ 0 < collar ∧
      ∀ {nearFactor gap width pitch clearance colors G B0 reach margin : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4) (p : Site 4)
      (R : Box 4) (code : ℕ) (_hcode : code ∈ actualRunCandidateCodes F R reach margin x p)
      (C : HalfOpenLatticeBox 4) (original : ↥P) (negative : Bool)
      (color : ℕ → ℕ)
      (_hcolorBound : ∀ k ∈ jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p,
        color k < colors)
      (_hcolorInj : Set.InjOn color
        (jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x p : Set ℕ)),
      (F.boxAt x C.lower).lower = p →
      (∀ i, (depth : ℤ) ≤ C.upper i - C.lower i ∧ C.upper i - C.lower i ≤ (width : ℤ)) →
      (∀ i, (original.val i : ℤ) ∣ C.upper i - C.lower i) →
      (∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i →
        (depth : ℤ) ≤ |C.lower i - level| ∧ (depth : ℤ) ≤ |C.upper i - level|) →
      38 ≤ nearFactor → 2 * (collar + a) + width ≤ gap →
      max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal) ≤ clearance →
      max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal) +
        2 * paletteTubeRadius (3 * colors) pitch clearance ≤ gap →
      ((width + 2 * collar : ℕ) : ℤ) + (augmentedRoutingPeriod g0 terminal : ℤ) + (a : ℤ) ≤ pitch →
      (K : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch →
      width + 2 * collar ≤ B0 → 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0 →
      g0 ≤ G → G ≤ clearance → max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal) + G ≤ gap →
      paletteTubeRadius (3 * colors) pitch clearance + G ≤ gap →
      ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale)
          (max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal)) pitch clearance,
        T.carrierCount ≤ bound * (1 + (8 * (actualCoarseChartBound 4 3)^2) * K) ∧
        (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          ∃ decoration : JointPaletteDecoration bound (actualCoarseChartBound 4 3),
            U.slot = 3 * color (decoratedPaletteCode code decoration) + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ H, actualCarrierVector F x P (T.positiveRegion.atAnchor p) H =
          signedRunTransfer negative (actualCarrierVector F x P C.finsetCells H) := by
  have hMpos : 0 < augmentedRoutingPeriod g0 terminal := Nat.mul_pos hg0 ht
  have hapos : 0 < a := hg0.trans_le ha
  have haMint : Int.ModEq (augmentedRoutingPeriod g0 terminal : ℤ) (a : ℤ) 1 := by exact_mod_cast haM
  obtain ⟨depth, bound, collar, hdepth, hcollar, reduce⟩ :=
    exists_actualSignedCompactReplacementFamily hV hP (augmentedRoutingPeriod g0 terminal) hMpos hM a hapos haMint
  obtain ⟨K, gen⟩ := hP.exists_normalized_compact_array_family terminal g0 a hg0 ht ha haM hM
  refine ⟨depth, bound, collar, K, hdepth, hcollar, ?_⟩
  intro nf gap width pitch clearance colors G B0 reach margin F x p R code hcode C original negative
    color hcolorBound hcolorInj hanchor hwidth hgrid havoid hfactor hinverse hclear hbudget hroom hpitch
    hB0core hB0run hG hGclear hcut hgap
  obtain ⟨g, ι, S, B, tile, hcard, hboxes, hvector⟩ :=
    reduce nf gap width F x C original (!negative) (by omega) hinverse hwidth hgrid havoid
  have hworkBudget : (width : ℤ) + (collar : ℤ) ≤ gap := by
    have hh : (2 * (collar + a) + width : ℕ) ≤ (gap : ℤ) := by exact_mod_cast hinverse
    push_cast at hh
    omega
  have hcomponentGrid (j : ι) (hj : j ∈ S) (i : Fin 4) :
      ((tile j).val i : ℤ) ∣ (B j).upper i - (B j).lower i := by
    have hh := ((hboxes j hj).2.1 i).2.1
    have he : ((B j).translate (-g)).upper i - ((B j).translate (-g)).lower i =
        (B j).upper i - (B j).lower i := by
      simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
      ring
    rw [he] at hh
    exact hh
  have hcomponentNear (j : ι) (hj : j ∈ S) : CoordinateDistLE (5 * F.scale) (B j).lower p := by
    rw [← hanchor]
    exact compactPacketComponent_lower_near_request_anchor F x C (B j) width collar (Nat.cast_nonneg _)
      (fun i => (hwidth i).2) hworkBudget (hboxes j hj).1
  obtain ⟨T, hTcount, hTreal, hTmeta, hTslot, hTphysical, hTvector⟩ :=
    gen F x p R code hcode S B tile hcard color hcolorBound hcolorInj
      (fun j hj => (hboxes j hj).2.2.2.1) hcomponentGrid
      (fun j hj => (hboxes j hj).2.2.1) hcomponentNear
      (fun j hj => (hboxes j hj).2.2.2.2.1)
      (fun j hj => (hboxes j hj).2.2.2.2.2.1)
      (fun j hj => (hboxes j hj).2.2.2.2.2.2)
      hfactor hclear hbudget hroom hpitch (by omega) hB0core hB0run hG hGclear hcut hgap
  refine ⟨T, hTcount, hTreal, hTmeta, hTslot, hTphysical, ?_⟩
  intro H
  rw [hTvector, hvector]
  cases negative <;> simp [signedRunTransfer]

end ContinuousRectangleTilings

end

/-!
# Literal core geometry read back from actual compact requests

The selected real joint class supplies original-grid divisibility and
padding against its complete actual radius-five source atlas. Bounds are
from the shared core template; the request anchor is its actual owner.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem WholeClassRunTuple.actual_core_geometry
    {nearFactor gap reach margin meshBound M base h0 A window N padding : ℕ}
    {P : Finset (Box 4)} {R : Box 4}
    (data : WholeClassRunTuple P R M base h0 A window N)
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
    (source : Site 4) (hreal : data.IsRealized F margin hexcl x source)
    (hmesh : ∀ i, (R i : ℕ) ≤ meshBound) (hscale : meshBound ≤ F.scale)
    (hreach : 9 * F.scale ≤ reach) (hmarginScale : margin ≤ F.scale)
    (original : ↥P) (hAR : ∀ i, (original.val i : ℤ) ∣ (R i : ℤ))
    (hM : ∀ i, (original.val i : ℕ) ∣ M) (hpad : padding ≤ h0) (hmargin : padding ≤ margin) :
    let C := runGeometryBox (source + data.family.origin) data.template.core
    (∀ i, (padding : ℤ) ≤ C.upper i - C.lower i ∧ C.upper i - C.lower i ≤ (base + M + h0 : ℕ)) ∧
    (∀ i, (original.val i : ℤ) ∣ C.upper i - C.lower i) ∧
    ∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i →
      (padding : ℤ) ≤ |C.lower i - level| ∧ (padding : ℤ) ≤ |C.upper i - level| := by
  dsimp only
  obtain ⟨phase, label, _, _, hfamily⟩ := hreal.1
  obtain ⟨template, hcore, _, _⟩ := data.template.exists_of_eq_translate hfamily
  have horigin := congrArg AlignedAnchorClass.origin hfamily
  have hfringe := (localCatalogueFamily F x R phase reach margin (hexcl x phase) source label).fringe_dvd original.val hAR
  have hcorediv := template.core_side_dvd original.val (fun i => by exact_mod_cast hfringe i) hM
  have havoid := actual_selected_core_avoid_atlas (A := 5) F x R phase (hexcl x phase) source label
    hmesh hscale hreach hmarginScale template hpad hmargin
  refine ⟨?_, ?_, ?_⟩
  · intro i
    change (padding : ℤ) ≤ (source + data.family.origin) i + (data.template.core i : ℤ) -
      (source + data.family.origin) i ∧
      (source + data.family.origin) i + (data.template.core i : ℤ) - (source + data.family.origin) i ≤ (base + M + h0 : ℕ)
    rw [add_sub_cancel_left]
    exact ⟨by exact_mod_cast hpad.trans (data.template.bounds i).1,
      by exact_mod_cast Nat.le_of_lt (data.template.bounds i).2.1⟩
  · intro i
    change (original.val i : ℤ) ∣ (source + data.family.origin) i + (data.template.core i : ℤ) - (source + data.family.origin) i
    rw [add_sub_cancel_left]
    rw [hcore] at hcorediv
    exact_mod_cast hcorediv i
  · simpa only [horigin, hcore] using havoid

end ContinuousRectangleTilings

end

/-!
# Each actual signed compact request has a complete positive family

All source geometry, inverse components, placements and correction
packets are derived from the selected actual class and real request code.
The resulting family reads back exactly the finite-key compact target.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem exists_actual_compact_request_family
    {P : Finset (Box 4)} (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (terminal g0 a : ℕ) (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ depth bound collar K : ℕ, a ≤ depth ∧ 0 < collar ∧
      ∀ {nearFactor gap width pitch clearance colors G B0 reach margin meshBound base h0 A window N : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap)
      (R : Box 4)
      (hexcl : ∀ x phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) R phase reach margin))
      (selected : WholeClassSelectorFamily P R (augmentedRoutingPeriod g0 terminal) base h0 A window N)
      (_hvalid : ∀ phase rank x p, WholeClassProfileSelectionValid F margin hexcl phase rank x p (selected phase rank x p))
      (x : FreeBinaryShift 4)
      (r : ChosenCompactRequestIndex (reach := reach) F margin selected x)
      (original : ↥P) (negative : Bool)
      (color : ℕ → ℕ)
      (_hcolorBound : ∀ k ∈ jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x r.1,
        color k < colors)
      (_hcolorInj : Set.InjOn color
        (jointPalettePotentialRequests F R reach margin bound (actualCoarseChartBound 4 3) x r.1 : Set ℕ)),
      (∀ i, (R i : ℕ) ≤ meshBound) → meshBound ≤ F.scale →
      9 * F.scale ≤ reach → margin ≤ F.scale →
      (∀ i, (original.val i : ℤ) ∣ (R i : ℤ)) →
      depth ≤ h0 → depth ≤ margin → base + augmentedRoutingPeriod g0 terminal + h0 ≤ width →
      38 ≤ nearFactor → 2 * (collar + a) + width ≤ gap →
      max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal) ≤ clearance →
      max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal) +
        2 * paletteTubeRadius (3 * colors) pitch clearance ≤ gap →
      ((width + 2 * collar : ℕ) : ℤ) + (augmentedRoutingPeriod g0 terminal : ℤ) + (a : ℤ) ≤ pitch →
      (K : ℤ) * (positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G : ℤ) ≤ pitch →
      width + 2 * collar ≤ B0 → 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0 →
      g0 ≤ G → G ≤ clearance → max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal) + G ≤ gap →
      paletteTubeRadius (3 * colors) pitch clearance + G ≤ gap →
      ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale)
          (max (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal)) pitch clearance,
        T.carrierCount ≤ bound * (1 + (8 * (actualCoarseChartBound 4 3)^2) * K) ∧
        (∀ center ∈ T.centers, ∀ i, r.1 i + center i ∈ actualEndpointLevels F x 8 r.1 i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          ∃ decoration : JointPaletteDecoration bound (actualCoarseChartBound 4 3),
            U.slot = 3 * color (decoratedPaletteCode r.2.val decoration) + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x r.1 terminal g0 B0 G ∧
        ∀ H, T.positiveRegion.normalizedVector F x r.1 H = compactCodeTarget F selected negative x r.1 r.2.val H := by
  obtain ⟨depth, bound, collar, K, hdepth, hcollar, gen⟩ :=
    exists_normalized_actual_signed_compact_family hV hP terminal g0 a hg0 ht ha haM hM
  refine ⟨depth, bound, collar, K, hdepth, hcollar, ?_⟩
  intro nf gap width pitch clearance colors G B0 reach margin meshBound base h0 A window N
    F R hexcl selected hvalid x r original negative color hcolorBound hcolorInj hmesh hscale hreach
    hmarginScale hAR hpad hmargin hwidth hfactor hinverse hclear hbudget hroom hpitch
    hB0core hB0run hG hGclear hcut hgap
  let c := chosenCompactCoordinates (reach := reach) F margin selected x r
  let cls := compactRequestSelectedClass (reach := reach) F margin selected x r
  have hc := chosenCompactCoordinates_spec (reach := reach) F margin selected x r
  have hs : selected c.sourcePhase c.rank x (r.1 + c.source.lower) = some cls.data := cls.selected_eq
  have hreal : cls.data.IsRealized F margin hexcl x (r.1 + c.source.lower) := by
    have hv := hvalid c.sourcePhase c.rank x (r.1 + c.source.lower)
    rw [hs] at hv
    exact hv.1
  have hcore : c.IsChosenCompactCore (some cls.data) := by
    have h := hc.2
    rw [hs] at h
    exact h
  have hcandidate := (mem_chosenCompactCoreRequests_iff F margin selected x r.1 r.2.val).mp r.2.property |>.1
  let C := runGeometryBox (r.1 + c.source.lower + cls.data.family.origin) cls.data.template.core
  have hgeometry := cls.data.actual_core_geometry F x hexcl (r.1 + c.source.lower) hreal
    hmesh hscale hreach hmarginScale original hAR (hM original.val original.property) hpad hmargin
  have hwidthC : ∀ i, (depth : ℤ) ≤ C.upper i - C.lower i ∧ C.upper i - C.lower i ≤ (width : ℤ) := by
    intro i
    exact ⟨(hgeometry.1 i).1, (hgeometry.1 i).2.trans (by exact_mod_cast hwidth)⟩
  have hanchor : (F.boxAt x C.lower).lower = r.1 :=
    (chosen_compact_core_owner_readback F x margin r.1 (data := cls.data) hcandidate hc.1 hcore).2
  obtain ⟨T, hTcount, hTreal, hTmeta, hTslot, hTphysical, hTvector⟩ :=
    gen F x r.1 R r.2.val hcandidate C original negative color hcolorBound hcolorInj
      hanchor hwidthC hgeometry.2.1 hgeometry.2.2 hfactor hinverse hclear hbudget hroom hpitch
      hB0core hB0run hG hGclear hcut hgap
  refine ⟨T, hTcount, hTreal, hTmeta, hTslot, hTphysical, ?_⟩
  intro H
  change chargeShift P (-r.1) (actualCarrierVector F x P (T.positiveRegion.atAnchor r.1) (H.translate r.1)) = _
  rw [hTvector]
  have hh := normalized_actual_core_eq_compactCodeTarget F selected negative x r.1 r.2.val c cls.data hc.1 hs hcore H
  simpa only [runGeometryCells_eq_finsetCells_palette] using hh

end ContinuousRectangleTilings

end

/-!
# Joint indexing of all actual tagged source requests

Compact and original-run codes are disjoint by their decoded kind.
Outer tags and finite decorations therefore give a literal injective
packet-label alphabet. The number of actual base requests has a bound
before the physical guard and regulated scale.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem chosenCompactCoreRequests_disjoint_active
    {nearFactor gap reach : ℕ} {P : Finset (Box 4)} {R : Box 4} {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (margin : ℕ)
    (selected : WholeClassSelectorFamily P R M base h0 A window N)
    (x : FreeBinaryShift 4) (p : Site 4) :
    Disjoint (chosenCompactCoreRequests (reach := reach) F margin selected x p)
      (chosenActiveRunRequests (reach := reach) F margin selected x p) := by
  apply Finset.disjoint_left.mpr
  intro code hc ha
  obtain ⟨_, c, hd, hcore⟩ := (mem_chosenCompactCoreRequests_iff F margin selected x p code).mp hc
  obtain ⟨_, e, he, hactive⟩ := (mem_chosenActiveRunRequests_iff F margin selected x p code).mp ha
  have hce : e = c := Option.some.inj (he.symm.trans hd)
  subst e
  cases hs : selected c.sourcePhase c.rank x (p + c.source.lower) with
  | none => simp only [hs, RunCandidateCoordinates.IsChosenCompactCore] at hcore
  | some data =>
    rw [hs] at hcore hactive
    obtain ⟨_, _, i, _, _, _, hkind, _, _, _, _⟩ := hactive
    have hh := congrArg Fin.val (hcore.2.2.1.symm.trans hkind)
    change 0 = i.val + 1 at hh
    omega

section

variable {I : Type*} [Fintype I] {nearFactor gap reach : ℕ} {P : Finset (Box 4)}
    {M base h0 A window N : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) M base h0 A window N)
    (x : FreeBinaryShift 4) (p : Site 4)





omit [Fintype I] in
theorem actualSourceRequestBasePair_injective :
    Function.Injective (actualSourceRequestBasePair (reach := reach) F boxes margin selected x p) := by
  intro a b he
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have ht : a.1 = b.1 := congrArg Prod.fst he
      rcases a with ⟨t, a⟩
      rcases b with ⟨s, b⟩
      dsimp only at ht
      subst s
      have hab : a = b := Subtype.ext (congrArg Prod.snd he)
      cases hab
      rfl
    | inr b =>
      have ht : a.1 = b.1 := congrArg Prod.fst he
      rcases a with ⟨t, a⟩
      rcases b with ⟨s, b⟩
      dsimp only at ht
      subst s
      have hab : a.val = b.val := congrArg Prod.snd he
      exact False.elim (Finset.disjoint_left.mp (chosenCompactCoreRequests_disjoint_active F margin (selected t) x p)
        (hab ▸ a.property) b.property)
  | inr a =>
    cases b with
    | inl b =>
      have ht : a.1 = b.1 := congrArg Prod.fst he
      rcases a with ⟨t, a⟩
      rcases b with ⟨s, b⟩
      dsimp only at ht
      subst s
      have hab : a.val = b.val := congrArg Prod.snd he
      exact False.elim (Finset.disjoint_left.mp (chosenCompactCoreRequests_disjoint_active F margin (selected t) x p)
        b.property (hab ▸ a.property))
    | inr b =>
      have ht : a.1 = b.1 := congrArg Prod.fst he
      rcases a with ⟨t, a⟩
      rcases b with ⟨s, b⟩
      dsimp only at ht
      subst s
      have hab : a = b := Subtype.ext (congrArg Prod.snd he)
      cases hab
      rfl

omit [Fintype I] in
theorem actualSourceRequest_candidate_mem
    (j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p) :
    (actualSourceRequestBasePair F boxes margin selected x p j).2 ∈
      actualRunCandidateCodes F (boxes (actualSourceRequestBasePair F boxes margin selected x p j).1) reach margin x p := by
  cases j with
  | inl j => exact ((mem_chosenCompactCoreRequests_iff F margin (selected j.1) x p j.2.val).mp j.2.property).1
  | inr j => exact ((mem_chosenActiveRunRequests_iff F margin (selected j.1) x p j.2.val).mp j.2.property).1



theorem actualSourcePacketRequestCode_injective {components : ℕ} :
    Function.Injective (fun jd : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p ×
        JointPaletteDecoration components (actualCoarseChartBound 4 3) =>
      actualSourcePacketRequestCode F boxes margin selected x p jd.1 jd.2) := by
  intro a b he
  have hout :
      (Fintype.equivFin I (actualSourceRequestBasePair F boxes margin selected x p a.1).1,
        decoratedPaletteCode (actualSourceRequestBasePair F boxes margin selected x p a.1).2 a.2) =
      (Fintype.equivFin I (actualSourceRequestBasePair F boxes margin selected x p b.1).1,
        decoratedPaletteCode (actualSourceRequestBasePair F boxes margin selected x p b.1).2 b.2) := Encodable.encode_injective he
  have hin : ((actualSourceRequestBasePair F boxes margin selected x p a.1).2, a.2) =
      ((actualSourceRequestBasePair F boxes margin selected x p b.1).2, b.2) :=
    decoratedPaletteCode_injective (congrArg Prod.snd hout)
  have hdec : a.2 = b.2 := congrArg (fun pair : ℕ × JointPaletteDecoration components (actualCoarseChartBound 4 3) => pair.2) hin
  exact Prod.ext (actualSourceRequestBasePair_injective F boxes margin selected x p
    (Prod.ext ((Fintype.equivFin I).injective (congrArg Prod.fst hout)) (congrArg Prod.fst hin))) hdec



theorem actualSourcePacketRequestCode_mem {components : ℕ}
    (j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p)
    (decoration : JointPaletteDecoration components (actualCoarseChartBound 4 3)) :
    actualSourcePacketRequestCode F boxes margin selected x p j decoration ∈
      actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components := by
  exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, Finset.mem_image.mpr ⟨_,
    mem_jointPalettePotentialRequests F _ reach margin x p (actualSourceRequest_candidate_mem F boxes margin selected x p j) decoration, rfl⟩⟩

theorem actualSourceRequestIndex_card_le
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale) :
    Fintype.card (ActualSourceRequestIndex (reach := reach) F boxes margin selected x p) ≤
      2 * (∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A) := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_coe]
  have hc (tag : I) := chosenCompactCoreRequests_card_le F margin (selected tag) (hmesh tag) hreach x p
  have hr (tag : I) := chosenActiveRunRequests_card_le F margin (selected tag) (hmesh tag) hreach x p
  have hcs : (∑ tag, (chosenCompactCoreRequests (reach := reach) F margin (selected tag) x p).card) ≤
      ∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A := Finset.sum_le_sum (fun tag _ => hc tag)
  have hrs : (∑ tag, (chosenActiveRunRequests (reach := reach) F margin (selected tag) x p).card) ≤
      ∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A := Finset.sum_le_sum (fun tag _ => hr tag)
  have hh := add_le_add hcs hrs
  omega



theorem sum_actualSourceRequestTarget
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool) (H : HalfOpenLatticeBox 4) :
    (∑ j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p,
      actualSourceRequestTarget F boxes margin selected x p hM negative j H) =
      taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma, ← Finset.sum_add_distrib]
  unfold taggedActualSourceTarget
  apply Finset.sum_congr rfl
  intro tag _
  dsimp only [actualSourceRequestTarget, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_coe_sort (chosenCompactCoreRequests (reach := reach) F margin (selected tag) x p)
    (fun code => compactCodeTarget F (selected tag) (negative tag) x p code H)]
  rw [Finset.sum_coe_sort (chosenActiveRunRequests (reach := reach) F margin (selected tag) x p)
    (fun code => originalRunCodeTarget (selected tag) hM (negative tag) x p code H)]
  rfl

end

end ContinuousRectangleTilings

end

/-!
# Simultaneous positive union of all actual tagged source requests

The actual joint color field separates packet slots from different
compact/run requests and outer coefficient copies. Their family union
has the complete tagged source target and the proved uniform count.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_actual_joint_source_family
    {I : Type*} [Fintype I] {nearFactor gap reach M base h0 A window N components extent pitch clearance colors terminal g0 B0 G perRequest : ℕ}
    {P : Finset (Box 4)}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) M base h0 A window N)
    (x : FreeBinaryShift 4) (p : Site 4)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale)
    (color : ℕ → ℕ)
    (hcolorInj : Set.InjOn color
      (actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components : Set ℕ))
    (hfactor : 38 ≤ nearFactor) (hclear : extent ≤ clearance)
    (hbudget : extent + 2 * paletteTubeRadius (3 * colors) pitch clearance ≤ gap)
    (hexists : ∀ j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p,
      ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance,
        T.carrierCount ≤ perRequest ∧
        (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          ∃ decoration : JointPaletteDecoration components (actualCoarseChartBound 4 3),
            U.slot = 3 * color (actualSourcePacketRequestCode F boxes margin selected x p j decoration) + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        T.PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ H, T.positiveRegion.normalizedVector F x p H = actualSourceRequestTarget F boxes margin selected x p hM negative j H) :
    ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance,
      T.carrierCount ≤ (2 * (∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A)) * perRequest ∧
      (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
      (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
        ∃ code ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components,
          U.slot = 3 * color code + 1) ∧
      (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
      (T.packets.Nonempty → (F.boxAt x p).lower = p) ∧
      T.PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ H, T.positiveRegion.normalizedVector F x p H =
        taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H := by
  choose family hcount hreal hmeta hlocalSlot hdirectional hcurrent using hexists
  have hcross (j k : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p)
      (hne : j ≠ k) (U) (hU : U ∈ (family j).packets) (V) (hV : V ∈ (family k).packets) : U.slot ≠ V.slot := by
    intro he
    obtain ⟨d, hd⟩ := (hmeta j U hU).2.2.2
    obtain ⟨e, he'⟩ := (hmeta k V hV).2.2.2
    have hc : color (actualSourcePacketRequestCode F boxes margin selected x p j d) =
        color (actualSourcePacketRequestCode F boxes margin selected x p k e) := by omega
    have hcode := hcolorInj (actualSourcePacketRequestCode_mem F boxes margin selected x p j d)
      (actualSourcePacketRequestCode_mem F boxes margin selected x p k e) hc
    have hjk : (j, d) = (k, e) := actualSourcePacketRequestCode_injective F boxes margin selected x p hcode
    exact hne (congrArg Prod.fst hjk)
  obtain ⟨T, hTcount, hTreal, hTmeta, hTslot, hTsource, hTphysical, hTvector⟩ :=
    exists_actual_merged_protected_family F x p Finset.univ family le_rfl
      (fun j _ => hreal j)
      (fun j _ U hU => ⟨(hmeta j U hU).1, (hmeta j U hU).2.1, (hmeta j U hU).2.2.1⟩)
      (fun j _ k _ hne U hU V hV => hcross j k hne U hU V hV)
      (fun j _ => hlocalSlot j) hfactor hclear hbudget
      (by simpa only [Finset.card_univ] using actualSourceRequestIndex_card_le F boxes margin selected x p hmesh hreach)
      (fun j _ => hcount j) (fun j _ => hdirectional j)
  refine ⟨T, hTcount, hTreal, ?_, hTslot, ?_, hTphysical, ?_⟩
  · intro U hU
    obtain ⟨j, _, hj⟩ := hTsource U hU
    obtain ⟨decoration, hd⟩ := (hmeta j U hj).2.2.2
    refine ⟨(hTmeta U hU).1, (hTmeta U hU).2.1, (hTmeta U hU).2.2, ?_⟩
    exact ⟨_, actualSourcePacketRequestCode_mem F boxes margin selected x p j decoration, hd⟩
  · rintro ⟨U, hU⟩
    obtain ⟨j, _, _⟩ := hTsource U hU
    exact actualRunCandidateCodes_canonical F _ margin x p
      ⟨_, actualSourceRequest_candidate_mem F boxes margin selected x p j⟩
  · intro H
    change chargeShift P (-p) (actualCarrierVector F x P (T.positiveRegion.atAnchor p) (H.translate p)) = _
    rw [hTvector]
    simp only [map_sum]
    change (∑ j : ActualSourceRequestIndex (reach := reach) F boxes margin selected x p,
      (family j).positiveRegion.normalizedVector F x p H) = _
    simp_rw [hcurrent]
    exact sum_actualSourceRequestTarget F boxes margin selected x p hM negative H

end ContinuousRectangleTilings

end

/-!
# Explicit numerical budgets and actual outer-color pullback

These are scalar room/guard inequalities only. They contain no packet
positions, source geometry, tilings or supplied family placements.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical





theorem paletteTubeRadius_three_colors (colors pitch clearance : ℕ) :
    paletteTubeRadius (3 * colors) pitch clearance = paletteTubeRadius colors (3 * pitch) clearance := by
  unfold paletteTubeRadius
  ring

namespace ActualSourcePacketBudget

variable {nearFactor gap terminal g0 a width collar Kcompact Krun colors pitch clearance G B0 : ℕ}
    (T : ActualSourcePacketBudget nearFactor gap terminal g0 a width collar Kcompact Krun colors pitch clearance G B0)

include T

theorem family_budget : actualSourcePacketExtent terminal g0 a width collar +
    2 * paletteTubeRadius (3 * colors) pitch clearance ≤ gap := by
  rw [paletteTubeRadius_three_colors]
  have h := T.budget
  omega

theorem extent_clear : actualSourcePacketExtent terminal g0 a width collar ≤ clearance := by
  have h := T.clear
  omega

theorem medium_clear : G ≤ clearance := by
  have h := T.clear
  omega

theorem run_small : a * augmentedRoutingPeriod g0 terminal ≤ gap := by
  have h := T.budget
  have he := le_max_right (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal)
  change a * augmentedRoutingPeriod g0 terminal ≤ actualSourcePacketExtent terminal g0 a width collar at he
  omega

theorem run_room : 2 * clearance + (3 * colors) * pitch ≤ gap := by
  have h := T.family_budget
  unfold paletteTubeRadius at h
  omega

theorem cut : actualSourcePacketExtent terminal g0 a width collar + G ≤ gap := by
  have h := T.budget
  omega

theorem run_cut : a * augmentedRoutingPeriod g0 terminal + G ≤ gap := by
  have h := T.cut
  have he := le_max_right (width + 2 * collar) (a * augmentedRoutingPeriod g0 terminal)
  change a * augmentedRoutingPeriod g0 terminal ≤ actualSourcePacketExtent terminal g0 a width collar at he
  omega

theorem lane_gap : paletteTubeRadius (3 * colors) pitch clearance + G ≤ gap := by
  rw [paletteTubeRadius_three_colors]
  have h := T.budget
  omega

end ActualSourcePacketBudget

theorem actualSourcePotentialPacketRequests_tag_mem
    {I : Type*} [Fintype I] {nearFactor gap reach components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (x : FreeBinaryShift 4) (p : Site 4) (tag : I) {k : ℕ}
    (hk : k ∈ jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) x p) :
    taggedRunRequestCode (Fintype.equivFin I tag) k ∈
      actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components :=
  Finset.mem_biUnion.mpr ⟨tag, Finset.mem_univ _, Finset.mem_image.mpr ⟨k, hk, rfl⟩⟩

theorem actualSourceInnerColor_bound
    {I : Type*} [Fintype I] {nearFactor gap reach components colors : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (x : FreeBinaryShift 4) (p : Site 4) (color : ℕ → ℕ)
    (hbound : ∀ k ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components, color k < colors)
    (tag : I) : ∀ k ∈ jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) x p,
      color (taggedRunRequestCode (Fintype.equivFin I tag) k) < colors := by
  intro k hk
  exact hbound _ (actualSourcePotentialPacketRequests_tag_mem F boxes margin x p tag hk)

theorem actualSourceInnerColor_injective
    {I : Type*} [Fintype I] {nearFactor gap reach components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (x : FreeBinaryShift 4) (p : Site 4) (color : ℕ → ℕ)
    (hinj : Set.InjOn color (actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components : Set ℕ))
    (tag : I) : Set.InjOn (fun k => color (taggedRunRequestCode (Fintype.equivFin I tag) k))
      (jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) x p : Set ℕ) := by
  intro k hk l hl he
  have h := hinj (actualSourcePotentialPacketRequests_tag_mem F boxes margin x p tag hk)
    (actualSourcePotentialPacketRequests_tag_mem F boxes margin x p tag hl) he
  have hh : (Fintype.equivFin I tag, k) = (Fintype.equivFin I tag, l) := Encodable.encode_injective h
  exact congrArg Prod.snd hh

end ContinuousRectangleTilings

end

/-!
# Tag-indexed original tiles for the actual positive source family

Only actual selected class data, genuine private colors and explicit
scalar room inequalities are inputs. Compact inverse components, all
private placements, literal positive corrections and original run
packets are constructed, and the whole source family is merged here.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_actual_pointwise_tag_family
    {P : Finset (Box 4)} (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (terminal g0 a A : ℕ) (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ depth components collar Kcompact Krun : ℕ, a ≤ depth ∧ 0 < collar ∧
      ∀ {I : Type} [Fintype I] {nearFactor gap width pitch clearance colors G B0 reach margin meshBound base h0 window N : ℕ}
      (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4)
      (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin))
      (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) (augmentedRoutingPeriod g0 terminal) base h0 A window N)
      (_hvalid : ∀ tag phase rank x p, WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase)
        phase rank x p (selected tag phase rank x p))
      (x : FreeBinaryShift 4) (p : Site 4) (original : I → ↥P) (negative : I → Bool) (color : ℕ → ℕ)
      (_hcolorBound : ∀ k ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components, color k < colors)
      (_hcolorInj : Set.InjOn color (actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components : Set ℕ)),
      (∀ tag j, (boxes tag j : ℕ) ≤ meshBound) → meshBound ≤ F.scale →
      9 * F.scale ≤ reach → reach ≤ A * F.scale → margin ≤ F.scale →
      (∀ tag j, ((original tag).val j : ℤ) ∣ (boxes tag j : ℤ)) →
      depth ≤ h0 → depth ≤ margin → base + augmentedRoutingPeriod g0 terminal + h0 ≤ width → width ≤ 3 * F.scale →
      ActualSourcePacketBudget nearFactor gap terminal g0 a width collar Kcompact Krun colors pitch clearance G B0 →
      ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale)
          (actualSourcePacketExtent terminal g0 a width collar) pitch clearance,
        T.carrierCount ≤ (2 * (∑ tag, volume (boxes tag) * incomingRunTransferLoadBound 4 A)) *
          max (components * (1 + (8 * (actualCoarseChartBound 4 3)^2) * Kcompact)) Krun ∧
        (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
        (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
          ∃ code ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components,
            U.slot = 3 * color code + 1) ∧
        (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
        (T.packets.Nonempty → (F.boxAt x p).lower = p) ∧
        T.PhysicalDirectional F x p terminal g0 B0 G ∧
        ∀ H, T.positiveRegion.normalizedVector F x p H =
          taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H := by
  obtain ⟨depth, components, collar, Kcompact, hdepth, hcollar, genCompact⟩ :=
    exists_actual_compact_request_family hV hP terminal g0 a hg0 ht ha haM hM
  obtain ⟨Krun, genRun⟩ := exists_actual_original_run_request_family hP terminal g0 a A hg0 ht ha haM hM
  refine ⟨depth, components, collar, Kcompact, Krun, hdepth, hcollar, ?_⟩
  intro I _ nf gap width pitch clearance colors G B0 reach margin meshBound base h0 window N
    F boxes hexcl selected hvalid x p original negative color hcolorBound hcolorInj hmesh hscale hreach hreachUpper
    hmarginScale hAR hpad hmargin hwidth hcoreWidth budget
  have hmeshScale (tag : I) (j : Fin 4) : (boxes tag j : ℕ) ≤ F.scale := (hmesh tag j).trans hscale
  have hrunReach : 7 * F.scale ≤ reach := by omega
  have hrunCore : base + augmentedRoutingPeriod g0 terminal + h0 ≤ 3 * F.scale := hwidth.trans hcoreWidth
  have hg0core : g0 ≤ h0 := ha.trans (hdepth.trans hpad)
  have hg0margin : g0 ≤ margin := ha.trans (hdepth.trans hmargin)
  have hextent : a * augmentedRoutingPeriod g0 terminal ≤ actualSourcePacketExtent terminal g0 a width collar := le_max_right _ _
  apply exists_actual_joint_source_family F boxes margin selected x p hM negative hmeshScale hreachUpper color hcolorInj
    (by have h := budget.near; omega) budget.extent_clear budget.family_budget
  intro j
  cases j with
  | inl j =>
    let innerColor := fun k => color (taggedRunRequestCode (Fintype.equivFin I j.1) k)
    have hinnerBound := actualSourceInnerColor_bound F boxes margin x p color hcolorBound j.1
    have hinnerInj := actualSourceInnerColor_injective F boxes margin x p color hcolorInj j.1
    let r : ChosenCompactRequestIndex (reach := reach) F margin (selected j.1) x := ⟨p, j.2⟩
    obtain ⟨T, hcount, hreal, hmeta, hslot, hphysical, hcurrent⟩ :=
      genCompact F (boxes j.1) (fun x phase => hexcl x j.1 phase) (selected j.1) (hvalid j.1)
        x r (original j.1) (negative j.1) innerColor hinnerBound hinnerInj (hmesh j.1) hscale hreach hmarginScale (hAR j.1)
        hpad hmargin hwidth (by have h := budget.near; omega) budget.inverse budget.extent_clear budget.family_budget
        budget.room budget.compact_pitch budget.core_bound budget.run_bound budget.medium budget.medium_clear budget.cut budget.lane_gap
    refine ⟨T, hcount.trans (le_max_left _ _), hreal, ?_, hslot, hphysical, ?_⟩
    · intro U hU
      obtain ⟨hproper, hbound, hguard, decoration, hd⟩ := hmeta U hU
      exact ⟨hproper, hbound, hguard, decoration, hd⟩
    · exact hcurrent
  | inr j =>
    let innerColor := fun k => color (taggedRunRequestCode (Fintype.equivFin I j.1) k)
    have hinnerBound := actualSourceInnerColor_bound F boxes margin x p color hcolorBound j.1
    let r : ChosenOriginalRunRequestIndex (reach := reach) F margin (selected j.1) x := ⟨p, j.2⟩
    obtain ⟨T, hcount, hreal, hmeta, hslot, hphysical, hcurrent⟩ :=
      genRun F (boxes j.1) (fun x phase => hexcl x j.1 phase) (selected j.1) (hvalid j.1) x r (negative j.1)
        innerColor hinnerBound (hmesh j.1) hscale hrunReach hmarginScale hrunCore hg0core hg0margin
        (by have h := budget.near; omega) hextent budget.run_small budget.run_room budget.run_pitch budget.run_bound
        budget.medium budget.medium_clear budget.run_cut budget.lane_gap
    refine ⟨T, hcount.trans (le_max_right _ _), hreal, ?_, hslot, hphysical, ?_⟩
    · intro U hU
      obtain ⟨hproper, hbound, hguard, hd⟩ := hmeta U hU
      exact ⟨hproper, hbound, hguard, Sum.inr (Sum.inl ()), hd⟩
    · exact hcurrent

end ContinuousRectangleTilings

end

/-!
# Finite private-color keys retaining actual packet metadata

At the source anchor the finite key records precisely the active actual
potential label and its bounded color. This is sufficient to preserve
packet slots under coherent whole-family selection.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Topology Classical

theorem exists_actualSourcePotentialCatalogue
    {I : Type*} [Fintype I] {nearFactor gap reach components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin)) :
    ∃ codes : Finset ℕ, ∀ x p, actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components ⊆ codes := by
  have ht (tag : I) := exists_jointPalettePotentialCatalogue (components := components)
    (vertices := actualCoarseChartBound 4 3) F (boxes tag) margin (hmesh tag) (fun x phase => hexcl x tag phase)
  choose codes hcodes using ht
  refine ⟨Finset.univ.biUnion (fun tag => (codes tag).image (taggedRunRequestCode (Fintype.equivFin I tag))), ?_⟩
  intro x p k hk
  obtain ⟨tag, _, hk⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨raw, hraw, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_biUnion.mpr ⟨tag, Finset.mem_univ _, Finset.mem_image.mpr ⟨raw, hcodes tag x p hraw, rfl⟩⟩

theorem actualSourcePotentialPacketRequests_isLocallyConstant
    {I : Type*} [Fintype I] {nearFactor gap reach components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin))
    (p : Site 4) :
    IsLocallyConstant (fun x => actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have ht (tag : I) : ∀ᶠ y in 𝓝 x,
      jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) y p =
        jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) x p :=
    (jointPalettePotentialRequests_isLocallyConstant F (boxes tag) margin (fun x phase => hexcl x tag phase) (hmesh tag) p).eventually_eq x
  filter_upwards [Filter.eventually_all.mpr ht] with y hy
  unfold actualSourcePotentialPacketRequests
  simp only [hy]

theorem actualSourcePotentialPacketRequests_translate
    {I : Type*} [Fintype I] {nearFactor gap reach components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin))
    (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) :
    actualSourcePotentialPacketRequests (reach := reach) F boxes margin (shiftFree g x) (g + p) components =
      actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components := by
  unfold actualSourcePotentialPacketRequests
  simp only [jointPalettePotentialRequests_translate F _ margin (hmesh _) (fun x phase => hexcl x _ phase) g x p]

theorem actualSourcePotentialPacketRequests_canonical
    {I : Type*} [Fintype I] {nearFactor gap reach components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (x : FreeBinaryShift 4) (p : Site 4)
    (hne : (actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components).Nonempty) :
    (F.boxAt x p).lower = p := by
  obtain ⟨k, hk⟩ := hne
  obtain ⟨tag, _, htag⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨raw, hraw, _⟩ := Finset.mem_image.mp htag
  exact jointPalettePotentialRequests_canonical F (boxes tag) reach margin x p ⟨raw, hraw⟩





theorem coloredRequestLocalCode_zero_readback
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ) (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ)
    (colors : ℕ) (codes : Finset ℕ)
    (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    (x : FreeBinaryShift 4) (p : Site 4) (code : ↥codes) (c : Fin colors)
    (he : coloredRequestLocalCode requests color 0 colors codes hbound x p zeroColorKeyOffset code = some c) :
    code.val ∈ requests x p ∧ c.val = color x p code.val := by
  have hzero : p + zeroColorKeyOffset.val = p := add_zero p
  by_cases hm : code.val ∈ requests x p
  · simp only [coloredRequestLocalCode, hzero, dif_pos hm] at he
    exact ⟨hm, (congrArg Fin.val (Option.some.inj he)).symm⟩
  · simp only [coloredRequestLocalCode, hzero, dif_neg hm] at he
    cases he

theorem packetColorKeyAllowed_of_actual_metadata
    {P : Finset (Box 4)} {movie : Fin 4} {regionWindow extent pitch clearance B G colors : ℕ}
    (T : RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ) (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ)
    (codes : Finset ℕ) (hcodes : ∀ x p, requests x p ⊆ codes)
    (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    (x : FreeBinaryShift 4) (p : Site 4) (hcount : T.carrierCount ≤ B)
    (hmeta : ∀ U ∈ T.packets, U.kind.IsProper ∧ U.internal_margin = G ∧
      ∃ k ∈ requests x p, U.slot = 3 * color x p k + 1)
    (hslots : ∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) :
    PacketColorKeyAllowed B G colors codes (coloredRequestLocalCode requests color 0 colors codes hbound x p) T := by
  refine ⟨hcount, ?_, hslots⟩
  intro U hU
  obtain ⟨hp, hg, k, hk, hs⟩ := hmeta U hU
  refine ⟨hp, hg, ⟨k, hcodes x p hk⟩, ⟨color x p k, hbound x p k hk⟩, ?_, hs⟩
  simp only [coloredRequestLocalCode, zeroColorKeyOffset, add_zero, dif_pos hk]

theorem PacketColorKeyAllowed.actual_metadata
    {P : Finset (Box 4)} {movie : Fin 4} {regionWindow extent pitch clearance B G colors : ℕ}
    (T : RelativeProtectedPacketFamily P movie regionWindow extent pitch clearance)
    (requests : FreeBinaryShift 4 → Site 4 → Finset ℕ) (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ)
    (codes : Finset ℕ) (hbound : ∀ x p k, k ∈ requests x p → color x p k < colors)
    (x : FreeBinaryShift 4) (p : Site 4)
    (hallowed : PacketColorKeyAllowed B G colors codes (coloredRequestLocalCode requests color 0 colors codes hbound x p) T) :
    ∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
      ∃ code ∈ requests x p, U.slot = 3 * color x p code + 1 := by
  intro U hU
  obtain ⟨hp, hg, code, c, hv, hs⟩ := hallowed.packet_spec U hU
  obtain ⟨hm, hc⟩ := coloredRequestLocalCode_zero_readback requests color colors codes hbound x p code c hv
  refine ⟨hp, by have h := c.isLt; omega, hg, code.val, hm, ?_⟩
  rw [hs, hc]

end ContinuousRectangleTilings

end

/-!
# Continuous equivariant selection preserving actual private packet slots

The complete tuple key determines the actual source current. A finite
actual label/color key determines every retained private slot. Selecting
the entire positive family together preserves all geometry, count and
charge conditions, and actual proper coloring gives global separation.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical

theorem exists_actual_coherent_source_family
    {I : Type*} [Fintype I]
    {nearFactor gap reach margin M base h0 A window N components extent pitch clearance colors terminal g0 B0 G B L : ℕ}
    {P : Finset (Box 4)}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin))
    (selected : ∀ tag, WholeClassSelectorFamily P (boxes tag) M base h0 A window N)
    (hlocal : ∀ tag phase rank p, IsLocallyConstant (fun x => selected tag phase rank x p))
    (hshift : ∀ tag phase rank g x p, selected tag phase rank (shiftFree g x) (g + p) = selected tag phase rank x p)
    (codes : I → Finset ℕ)
    (catalogue : ∀ tag, Finset (Option (WholeClassRunTuple P (boxes tag) M base h0 A window N)))
    (hlookupBound : ∀ tag x p code, code ∈ codes tag → wholeClassLookupValue (selected tag) x p code ∈ catalogue tag)
    (hcandidate : ∀ tag x p, actualRunCandidateCodes F (boxes tag) reach margin x p ⊆ codes tag)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale)
    (hL : reach + 12 * F.scale ≤ L) (hcore : 3 * F.scale + (base + M + h0) ≤ L)
    (hM : ∀ C ∈ P, ∀ j : Fin 4, (C j : ℕ) ∣ M) (negative : I → Bool)
    (color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ)
    (hcolorBound : ∀ x p k, k ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components → color x p k < colors)
    (hcolorLocal : ∀ p k, IsLocallyConstant (fun x => color x p k))
    (hcolorShift : ∀ g x p k, color (shiftFree g x) (g + p) k = color x p k)
    (hcolorProper : ∀ x p q k l,
      k ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components →
      l ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x q components →
      (p, k) ≠ (q, l) → CoordinateDistLE (24 * F.scale) q p → color x p k ≠ color x q l)
    (hpointwise : ∀ x p, ∃ T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance,
      T.carrierCount ≤ B ∧
      (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
      (∀ U ∈ T.packets, U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
        ∃ code ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components,
          U.slot = 3 * color x p code + 1) ∧
      (∀ U ∈ T.packets, ∀ V ∈ T.packets, U.slot = V.slot → U = V) ∧
      T.PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ H, T.positiveRegion.normalizedVector F x p H = taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H) :
    ∃ family : FreeBinaryShift 4 → Site 4 → RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance,
      (∀ x p, (family x p).carrierCount ≤ B) ∧
      (∀ x p center, center ∈ (family x p).centers → ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
      (∀ x p U, U ∈ (family x p).packets → U.kind.IsProper ∧ U.slot < 3 * colors ∧ U.internal_margin = G ∧
        ∃ code ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components,
          U.slot = 3 * color x p code + 1) ∧
      (∀ x p U, U ∈ (family x p).packets → ∀ V ∈ (family x p).packets, U.slot = V.slot → U = V) ∧
      (∀ x p, (family x p).packets.Nonempty → (F.boxAt x p).lower = p) ∧
      (∀ x p, (family x p).PhysicalDirectional F x p terminal g0 B0 G) ∧
      (∀ x p H, (family x p).positiveRegion.normalizedVector F x p H = taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H) ∧
      (∀ p, IsLocallyConstant (fun x => family x p)) ∧
      (∀ g x p, family (shiftFree g x) (g + p) = family x p) ∧
      (∀ x p q U V, U ∈ (family x p).packets → V ∈ (family x q).packets →
        (p, U) ≠ (q, V) → CoordinateDistLE (24 * F.scale) q p → U.slot ≠ V.slot) ∧
      ∃ S : Finset (RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance),
        ∀ x p, family x p ∈ S := by
  let requests := fun x p => actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components
  obtain ⟨packetCodes, hpacketCodes⟩ := exists_actualSourcePotentialCatalogue (components := components) F boxes margin hmesh hexcl
  let extra := coloredRequestLocalCode requests color 0 colors packetCodes hcolorBound
  have hrLocal (p : Site 4) : IsLocallyConstant (fun x => requests x p) :=
    actualSourcePotentialPacketRequests_isLocallyConstant F boxes margin hmesh hexcl p
  have hrShift (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) : requests (shiftFree g x) (g + p) = requests x p :=
    actualSourcePotentialPacketRequests_translate F boxes margin hmesh hexcl g x p
  have heLocal (p : Site 4) : IsLocallyConstant (fun x => extra x p) :=
    coloredRequestLocalCode_isLocallyConstant requests color 0 colors packetCodes hcolorBound hrLocal hcolorLocal p
  have heShift (g : Site 4) (x : FreeBinaryShift 4) (p : Site 4) : extra (shiftFree g x) (g + p) = extra x p :=
    coloredRequestLocalCode_translate requests color 0 colors packetCodes hcolorBound hrShift hcolorShift g x p
  let Allowed := fun key : ActualSourceCurrentKey F boxes codes catalogue L × ColoredRequestLocalCode 0 packetCodes colors =>
    fun T : RelativeProtectedPacketFamily P (3 : Fin 4) (11 * F.scale) extent pitch clearance =>
      PacketColorKeyAllowed B G colors packetCodes key.2 T
  have hpoint (x : FreeBinaryShift 4) (p : Site 4) : ∃ T,
      Allowed (actualSourceCurrentKey F boxes selected codes catalogue hlookupBound L x p, extra x p) T ∧
      (∀ center ∈ T.centers, ∀ i, p i + center i ∈ actualEndpointLevels F x 8 p i) ∧
      T.PhysicalDirectional F x p terminal g0 B0 G ∧
      ∀ H, T.positiveRegion.normalizedVector F x p H = taggedActualSourceTarget (reach := reach) F boxes selected margin hM negative x p H := by
    obtain ⟨T, hc, hr, hm, hs, hd, hv⟩ := hpointwise x p
    refine ⟨T, ?_, hr, hd, hv⟩
    exact packetColorKeyAllowed_of_actual_metadata T requests color packetCodes hpacketCodes hcolorBound x p hc
      (fun U hU => ⟨(hm U hU).1, (hm U hU).2.2.1, (hm U hU).2.2.2⟩) hs
  obtain ⟨family, hfamily, hl, hs, hfinite⟩ :=
    exists_coherent_tagged_actual_source_family_selection F boxes selected codes catalogue hlookupBound
      hlocal hshift extra heLocal heShift margin hM negative hmesh hL hcore hexcl hcandidate
      id Allowed (by omega) (by omega) hpoint
  have ha (x : FreeBinaryShift 4) (p : Site 4) :
      PacketColorKeyAllowed B G colors packetCodes (extra x p) (family x p) := (hfamily x p).1
  have hm (x : FreeBinaryShift 4) (p : Site 4) :=
    PacketColorKeyAllowed.actual_metadata (family x p) requests color packetCodes hcolorBound x p (ha x p)
  refine ⟨family, (fun x p => (ha x p).count), (fun x p => (hfamily x p).2.1), hm,
    (fun x p => (ha x p).slots), ?_, (fun x p => (hfamily x p).2.2.1),
    (fun x p => (hfamily x p).2.2.2), hl, hs, ?_, hfinite⟩
  · intro x p hn
    obtain ⟨U, hU⟩ := hn
    obtain ⟨k, hk, _⟩ := (hm x p U hU).2.2.2
    exact actualSourcePotentialPacketRequests_canonical F boxes margin x p ⟨k, hk⟩
  · intro x p q U V hU hV hne hnear hslot
    by_cases hpq : p = q
    · subst q
      exact hne (Prod.ext rfl ((ha x p).slots U hU V hV hslot))
    · obtain ⟨k, hk, hUk⟩ := (hm x p U hU).2.2.2
      obtain ⟨l, hl, hVl⟩ := (hm x q V hV).2.2.2
      have hn := hcolorProper x p q k l hk hl (fun he => hpq (congrArg Prod.fst he)) hnear
      apply hn
      omega

end ContinuousRectangleTilings

end

/-!
# Actual private source colors with a uniform pre-geometry palette

The numerical palette depends only on finite macroboxes, the fixed
source reach factor and the compact component bound. The actual colors
are constructed continuously and equivariantly on regulated geometry.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical





theorem actualSourcePotentialPacketRequests_card_le
    {I : Type*} [Fintype I] {nearFactor gap reach A components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale)
    (x : FreeBinaryShift 4) (p : Site 4) :
    (actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components).card ≤
      actualSourcePotentialLoad boxes A components := by
  unfold actualSourcePotentialPacketRequests actualSourcePotentialLoad
  calc
    _ ≤ ∑ tag : I, ((jointPalettePotentialRequests F (boxes tag) reach margin components
        (actualCoarseChartBound 4 3) x p).image (taggedRunRequestCode (Fintype.equivFin I tag))).card := Finset.card_biUnion_le
    _ ≤ ∑ tag : I, (jointPalettePotentialRequests F (boxes tag) reach margin components (actualCoarseChartBound 4 3) x p).card :=
      Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
    _ ≤ _ := Finset.sum_le_sum (fun tag _ => jointPalettePotentialRequests_card_le F (boxes tag) reach margin
      (hmesh tag) hreach x p)

theorem exists_continuous_actual_source_packet_coloring
    {I : Type*} [Fintype I] {nearFactor gap reach A components : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (boxes : I → Box 4) (margin : ℕ)
    (hmesh : ∀ tag j, (boxes tag j : ℕ) ≤ F.scale) (hreach : reach ≤ A * F.scale)
    (hexcl : ∀ x tag phase, MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase reach margin)) :
    ∃ color : FreeBinaryShift 4 → Site 4 → ℕ → ℕ,
      (∀ p k, IsLocallyConstant (fun x => color x p k)) ∧
      (∀ g x p k, color (shiftFree g x) (g + p) k = color x p k) ∧
      (∀ x p k, k ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components →
        color x p k < actualSourceColorBound boxes A components) ∧
      ∀ x p q k l,
        k ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components →
        l ∈ actualSourcePotentialPacketRequests (reach := reach) F boxes margin x q components →
        (p, k) ≠ (q, l) → CoordinateDistLE (24 * F.scale) q p → color x p k ≠ color x q l := by
  obtain ⟨color, hl, hs, hb, hp⟩ := exists_continuous_actual_owner_slot_coloring F 24 25
    (actualSourcePotentialLoad boxes A components) (by decide)
    (fun x p => actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components)
    (actualSourcePotentialPacketRequests_isLocallyConstant F boxes margin hmesh hexcl)
    (actualSourcePotentialPacketRequests_translate F boxes margin hmesh hexcl)
    (actualSourcePotentialPacketRequests_canonical F boxes margin)
    (actualSourcePotentialPacketRequests_card_le F boxes margin hmesh hreach)
  refine ⟨color, hl, hs, hb, ?_⟩
  intro x p q k l hk hl hn hnear
  exact hp x p q k l hk hl hnear.symm hn

end ContinuousRectangleTilings

end

/-!
# End-to-end assembly from actual regulated data and numerical budgets

The actual private colors, finite selector keys, simultaneous positive
families, continuous equivariant selection, exact owner residuals and
global tiling are constructed. No positive placement, family existence,
charge-balance or continuity certificate is supplied as a premise.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Topology Classical



theorem four_dimensional_tiling_of_actual_numerical_data
    {P : Finset (Box 4)} (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (terminal g0 a A : ℕ) (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ depth components collar Kcompact Krun : ℕ, a ≤ depth ∧ 0 < collar ∧
      ∀ {nearFactor gap width pitch clearance G B0 reach margin meshBound base h0 window N fillerL : ℕ}
      (palette : Finset (Box 4)) (macroA macroB : ℕ+) (c : Box 4 → ℤ)
      (_hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
        (c R * macroVariantWeight e) * (volume (expandedBox macroA macroB R e) : ℤ)) = 1)
      (F : RegulatedFaceFamily 4 nearFactor gap)
      (hexcl : ∀ x (tag : MacroCoefficientCopy palette c) phase,
        MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box macroA macroB) phase reach margin))
      (selected : ∀ tag : MacroCoefficientCopy palette c,
        WholeClassSelectorFamily P (tag.box macroA macroB) (augmentedRoutingPeriod g0 terminal) base h0 A window N)
      (_hvalid : ∀ tag phase rank x p, WholeClassProfileSelectionValid F margin (fun x phase => hexcl x tag phase)
        phase rank x p (selected tag phase rank x p))
      (_hlocal : ∀ tag phase rank p, IsLocallyConstant (fun x => selected tag phase rank x p))
      (_hshift : ∀ tag phase rank g x p, selected tag phase rank (shiftFree g x) (g + p) = selected tag phase rank x p)
      (_hfinite : ∀ tag phase rank, ∃ S : Finset (Option (WholeClassRunTuple P (tag.box macroA macroB)
        (augmentedRoutingPeriod g0 terminal) base h0 A window N)), ∀ x p, selected tag phase rank x p ∈ S)
      (original : MacroCoefficientCopy palette c → ↥P),
      (∀ (tag : MacroCoefficientCopy palette c) j, (tag.box macroA macroB j : ℕ) ≤ meshBound) → meshBound ≤ F.scale →
      9 * F.scale ≤ reach → reach ≤ A * F.scale → margin ≤ F.scale →
      (∀ tag j, ((original tag).val j : ℤ) ∣ (tag.box macroA macroB j : ℤ)) →
      depth ≤ h0 → depth ≤ margin → base + augmentedRoutingPeriod g0 terminal + h0 ≤ width → width ≤ 3 * F.scale →
      ActualSourcePacketBudget nearFactor gap terminal g0 a width collar Kcompact Krun
        (actualSourceColorBound (fun tag : MacroCoefficientCopy palette c => tag.box macroA macroB) A components)
        pitch clearance G B0 →
      DirectionalFillerAt P terminal 3 g0
        (actualCoarseChartBound 4 14 * actualSourceCarrierBound (fun tag : MacroCoefficientCopy palette c => tag.box macroA macroB)
          A components Kcompact Krun) B0 G fillerL →
      fillerL ≤ gap → HasContinuousTiling P := by
  obtain ⟨depth, components, collar, Kcompact, Krun, hdepth, hcollar, gen⟩ :=
    exists_actual_pointwise_tag_family hV hP terminal g0 a A hg0 ht ha haM hM
  refine ⟨depth, components, collar, Kcompact, Krun, hdepth, hcollar, ?_⟩
  intro nf gap width pitch clearance G B0 reach margin meshBound base h0 window N fillerL
    palette macroA macroB c hweights F hexcl selected hvalid hlocal hshift hfinite original
    hmesh hscale hreach hreachUpper hmarginScale hAR hpad hmargin hwidth hcoreWidth budget filler hfillerSize
  let boxes := fun tag : MacroCoefficientCopy palette c => tag.box macroA macroB
  let colors := actualSourceColorBound boxes A components
  let bound := actualSourceCarrierBound boxes A components Kcompact Krun
  have hmeshScale (tag : MacroCoefficientCopy palette c) (j : Fin 4) : (boxes tag j : ℕ) ≤ F.scale :=
    (hmesh tag j).trans hscale
  obtain ⟨color, hcolorLocal, hcolorShift, hcolorBound, hcolorProper⟩ :=
    exists_continuous_actual_source_packet_coloring (components := components) F boxes margin hmeshScale hreachUpper hexcl
  have hcolorInj (x : FreeBinaryShift 4) (p : Site 4) : Set.InjOn (color x p)
      (actualSourcePotentialPacketRequests (reach := reach) F boxes margin x p components : Set ℕ) := by
    intro k hk l hl he
    by_contra hn
    have hp := hcolorProper x p p k l hk hl (fun he => hn (congrArg Prod.snd he)) (by
      intro i
      simp only [sub_self, abs_zero]
      exact Nat.cast_nonneg _)
    exact hp he
  have hpointwise (x : FreeBinaryShift 4) (p : Site 4) := gen F boxes hexcl selected hvalid x p original
    MacroCoefficientCopy.negative (color x p) (hcolorBound x p) (hcolorInj x p) hmesh hscale hreach hreachUpper
    hmarginScale hAR hpad hmargin hwidth hcoreWidth budget
  have hcode (tag : MacroCoefficientCopy palette c) :=
    exists_actualRunCandidateCatalogue F (boxes tag) margin (hmeshScale tag) (fun x phase => hexcl x tag phase)
  choose codes hcodes using hcode
  have hlookup (tag : MacroCoefficientCopy palette c) := exists_wholeClassLookupCatalogue (selected tag) (hfinite tag) (codes tag)
  choose catalogue hnone hlookupBound using hlookup
  let keyRadius := reach + 12 * F.scale + (base + augmentedRoutingPeriod g0 terminal + h0)
  obtain ⟨family, hcount, hreal, hmeta, hslotsLocal, hcanonical, hphysical, hcurrent, hl, hs, hindices, _⟩ :=
    exists_actual_coherent_source_family (L := keyRadius) F boxes hexcl selected hlocal hshift codes catalogue hlookupBound hcodes
      hmeshScale (by dsimp only [keyRadius]; omega) (by dsimp only [keyRadius]; omega) hM
      MacroCoefficientCopy.negative color hcolorBound hcolorLocal hcolorShift hcolorProper (by
        intro x p
        obtain ⟨T, hc, hr, hm, hs, _, hd, hv⟩ := hpointwise x p
        exact ⟨T, hc, hr, hm, hs, hd, hv⟩)
  have hproper (x : FreeBinaryShift 4) (p) (U) (hU : U ∈ (family x p).packets) := (hmeta x p U hU).1
  have hslots (x : FreeBinaryShift 4) (p) (U) (hU : U ∈ (family x p).packets) :
      ∃ k < colors, U.slot = 3 * k + 1 := by
    obtain ⟨code, hc, he⟩ := (hmeta x p U hU).2.2.2
    exact ⟨color x p code, hcolorBound x p code hc, he⟩
  have hinternal (x : FreeBinaryShift 4) (p) (U) (hU : U ∈ (family x p).packets) : G ≤ U.internal_margin :=
    ((hmeta x p U hU).2.2.1).symm.le
  have hcoreSize : 3 * F.scale + (base + augmentedRoutingPeriod g0 terminal + h0) ≤ 11 * F.scale := by omega
  exact F.hasContinuousTiling_of_actual_tagged_family palette P macroA macroB c hweights hmesh hscale
    (by have hp := F.scale_pos; nlinarith) hexcl selected hvalid hP (Nat.mul_pos hg0 ht) hM hcoreSize family le_rfl
    (fun x p U hU => hreal x p U.center ((family x p).center_mem hU)) hproper hslots hindices hinternal
    budget.near budget.clear budget.guard budget.budget hcanonical hcount hl hs hphysical hcurrent filler hfillerSize

end ContinuousRectangleTilings

end

/-!
# End-to-end canonical assembly on actual regulated geometry

The shared whole-class selectors, all original-run routes and their
finite lookup catalogues are constructed canonically. The theorem now
requires only macro arithmetic, actual regulated exclusion, explicit
numerical room bounds and the terminal directional filler.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem four_dimensional_tiling_of_canonical_regulated_data
    {P : Finset (Box 4)} (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (terminal g0 a A : ℕ) (hg0 : 0 < g0) (ht : 0 < terminal) (ha : g0 ≤ a)
    (haM : Nat.ModEq (augmentedRoutingPeriod g0 terminal) a 1)
    (hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ augmentedRoutingPeriod g0 terminal) :
    ∃ depth components collar Kcompact Krun : ℕ, a ≤ depth ∧ 0 < collar ∧
      ∀ {nearFactor gap width pitch clearance G B0 reach margin meshBound base h0 fillerL : ℕ}
      (palette : Finset (Box 4)) (macroA macroB : ℕ+) (c : Box 4 → ℤ)
      (_hweights : (∑ R ∈ palette, ∑ e : MacroVariant 4,
        (c R * macroVariantWeight e) * (volume (expandedBox macroA macroB R e) : ℤ)) = 1)
      (F : RegulatedFaceFamily 4 nearFactor gap)
      (_hexcl : ∀ x (tag : MacroCoefficientCopy palette c) phase,
        MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (tag.box macroA macroB) phase reach margin))
      (original : MacroCoefficientCopy palette c → ↥P),
      (∀ (tag : MacroCoefficientCopy palette c) j, h0 ≤ (tag.box macroA macroB j : ℕ)) →
      (∀ (tag : MacroCoefficientCopy palette c) j, (tag.box macroA macroB j : ℕ) ≤ meshBound) →
      2 * meshBound ≤ base → meshBound ≤ F.scale →
      9 * F.scale ≤ reach → reach ≤ A * F.scale → margin ≤ F.scale →
      (∀ tag j, ((original tag).val j : ℤ) ∣ (tag.box macroA macroB j : ℤ)) →
      depth ≤ h0 → depth ≤ margin → base + augmentedRoutingPeriod g0 terminal + h0 ≤ width → width ≤ 3 * F.scale →
      ActualSourcePacketBudget nearFactor gap terminal g0 a width collar Kcompact Krun
        (actualSourceColorBound (fun tag : MacroCoefficientCopy palette c => tag.box macroA macroB) A components)
        pitch clearance G B0 →
      DirectionalFillerAt P terminal 3 g0
        (actualCoarseChartBound 4 14 * actualSourceCarrierBound (fun tag : MacroCoefficientCopy palette c => tag.box macroA macroB)
          A components Kcompact Krun) B0 G fillerL →
      fillerL ≤ gap → HasContinuousTiling P := by
  obtain ⟨depth, components, collar, Kcompact, Krun, hdepth, hcollar, gen⟩ :=
    four_dimensional_tiling_of_actual_numerical_data hV hP terminal g0 a A hg0 ht ha haM hM
  refine ⟨depth, components, collar, Kcompact, Krun, hdepth, hcollar, ?_⟩
  intro nf gap width pitch clearance G B0 reach margin meshBound base h0 fillerL
    palette macroA macroB c hweights F hexcl original hminmesh hmesh hmeshBase hscale
    hreach hreachUpper hmarginScale hAR hpad hmargin hwidth hcoreWidth budget filler hfillerSize
  have h0pos : 0 < h0 := hg0.trans_le (ha.trans (hdepth.trans hpad))
  have hMg : 0 < augmentedRoutingPeriod g0 terminal := Nat.mul_pos hg0 ht
  have hreachMesh : 2 * meshBound ≤ reach := by nlinarith
  have hmeshScale (tag : MacroCoefficientCopy palette c) (j : Fin 4) :
      (tag.box macroA macroB j : ℕ) ≤ F.scale := (hmesh tag j).trans hscale
  let selected := fun tag : MacroCoefficientCopy palette c =>
    actualWholeClassSelectorFamily F P (tag.box macroA macroB) margin (fun x phase => hexcl x tag phase)
      h0pos hMg (hminmesh tag) (hmesh tag) hmeshBase hreachMesh (hmeshScale tag) hreachUpper
      hP (original tag) (hAR tag) hM
  have hspec (tag : MacroCoefficientCopy palette c) :=
    actualWholeClassSelectorFamily_spec F P (tag.box macroA macroB) margin (fun x phase => hexcl x tag phase)
      h0pos hMg (hminmesh tag) (hmesh tag) hmeshBase hreachMesh (hmeshScale tag) hreachUpper
      hP (original tag) (hAR tag) hM
  have hfinite (tag : MacroCoefficientCopy palette c) :=
    actualWholeClassSelectorFamily_finite_ranges F P (tag.box macroA macroB) margin (fun x phase => hexcl x tag phase)
      h0pos hMg (hminmesh tag) (hmesh tag) hmeshBase hreachMesh (hmeshScale tag) hreachUpper
      hP (original tag) (hAR tag) hM
  exact gen palette macroA macroB c hweights F hexcl selected
    (fun tag => (hspec tag).1) (fun tag => (hspec tag).2.1) (fun tag => (hspec tag).2.2)
    hfinite original hmesh hscale hreach hreachUpper hmarginScale hAR hpad hmargin hwidth hcoreWidth budget filler hfillerSize

end ContinuousRectangleTilings

end

/-!
# All actual source room budgets can be chosen after the medium guard

The width and packet-count constants are fixed inputs. Once the filler
has returned its medium guard, pitch, clearance and coarse gap are chosen
by explicit finite arithmetic. The gap exceeds any prescribed lower bound.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

theorem exists_actualSourcePacketBudget
    (nearFactor terminal g0 a width collar Kcompact Krun colors G B0 lowerGap : ℕ)
    (hnear : 40 ≤ nearFactor) (hmedium : g0 ≤ G)
    (hcore : width + 2 * collar ≤ B0)
    (hrun : 2 * (a * augmentedRoutingPeriod g0 terminal) ≤ B0) :
    ∃ pitch clearance gap : ℕ, lowerGap ≤ gap ∧
      ActualSourcePacketBudget nearFactor gap terminal g0 a width collar Kcompact Krun colors pitch clearance G B0 := by
  let packetPitch := positiveFacePacketPitch (augmentedRoutingPeriod g0 terminal) a G
  let pitch := G + (width + 2 * collar + augmentedRoutingPeriod g0 terminal + a) + (Kcompact + Krun) * packetPitch
  let clearance := actualSourcePacketExtent terminal g0 a width collar + G
  let gap := lowerGap + (2 * (collar + a) + width) +
    (actualSourcePacketExtent terminal g0 a width collar + G + 2 * paletteTubeRadius colors (3 * pitch) clearance)
  have hpRoom : width + 2 * collar + augmentedRoutingPeriod g0 terminal + a ≤ pitch := by
    dsimp only [pitch]
    omega
  have hpCompact : Kcompact * packetPitch ≤ pitch := by
    dsimp only [pitch]
    rw [Nat.add_mul]
    omega
  have hpRun : Krun * packetPitch ≤ pitch := by
    dsimp only [pitch]
    rw [Nat.add_mul]
    omega
  refine ⟨pitch, clearance, gap, ?_, ?_⟩
  · dsimp only [gap]
    omega
  · refine ⟨hnear, ?_, le_rfl, ?_, ?_, ?_, ?_, hcore, hrun, hmedium, ?_⟩
    · dsimp only [gap]
      omega
    · dsimp only [gap]
      omega
    · have h : (((width + 2 * collar + augmentedRoutingPeriod g0 terminal + a : ℕ)) : ℤ) ≤ pitch := by
        exact_mod_cast hpRoom
      push_cast at h
      exact h
    · exact_mod_cast hpCompact
    · exact_mod_cast hpRun
    · dsimp only [pitch]
      omega

end ContinuousRectangleTilings

end

/-!
# The full global D4 construction from the uniform directional filler

All macro weights, dimensions, actual regulated partitions, routes,
private colors, positive packet unions and continuous selections are
constructed. The terminal filler is the only remaining geometric theorem
assumed. Its modulus is any fixed positive common side multiple.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem hasContinuousTiling_four_of_uniformDirectionalFiller_p2mProof_20c4c4a7052f
    {P : Finset (Box 4)} {terminal : ℕ}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P) (ht : 0 < terminal)
    (hSides : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ terminal)
    (filler : HasUniformDirectionalFiller P terminal (3 : Fin 4)) : HasContinuousTiling P := by
  obtain ⟨g0, hg0, fill⟩ := filler
  let M := augmentedRoutingPeriod g0 terminal
  have hMpos : 0 < M := Nat.mul_pos hg0 ht
  have hM : ∀ R ∈ P, ∀ j : Fin 4, (R j : ℕ) ∣ M := tile_sides_dvd_augmentedRoutingPeriod g0 hSides
  let a := M * g0 + 1
  have ha : g0 ≤ a := by have h := hMpos; dsimp only [a]; nlinarith
  have haM : Nat.ModEq M a 1 := by
    change (M * g0 + 1) % M = 1 % M
    simp only [Nat.add_mod, Nat.mul_mod_right, Nat.zero_add, Nat.mod_mod]
  obtain ⟨depth, components, collar, Kcompact, Krun, hdepth, hcollar, assemble⟩ :=
    four_dimensional_tiling_of_canonical_regulated_data hV hP terminal g0 a 9 hg0 ht ha haM hM
  let macroA : ℕ+ := ⟨2 * depth + 1, by omega⟩
  let macroB := macroAlternateScale macroA
  obtain ⟨c, hweights⟩ := hV.exists_canonical_macro_weights
  let boxes := fun tag : MacroCoefficientCopy P c => tag.box macroA macroB
  let meshBound := (Finset.univ : Finset (MacroCoefficientCopy P c × Fin 4)).sup (fun ti => (boxes ti.1 ti.2 : ℕ))
  have hmesh (tag : MacroCoefficientCopy P c) (j : Fin 4) : (boxes tag j : ℕ) ≤ meshBound :=
    Finset.le_sup (f := fun ti : MacroCoefficientCopy P c × Fin 4 => (boxes ti.1 ti.2 : ℕ)) (Finset.mem_univ (tag, j))
  have hmacroMin (tag : MacroCoefficientCopy P c) (j : Fin 4) : 2 * depth < (boxes tag j : ℕ) := by
    have hside : 1 ≤ (tag.1.1.val j : ℕ) := (tag.1.1.val j).property
    have hA : (macroA : ℕ) = 2 * depth + 1 := rfl
    have hB : (macroB : ℕ) = 2 * (macroA : ℕ) - 1 := rfl
    change 2 * depth < (macroSideScale macroA macroB (tag.1.2 j) : ℕ) * (tag.1.1.val j : ℕ)
    cases tag.1.2 j <;> simp only [macroSideScale, Bool.false_eq_true, if_false, if_true]
    · nlinarith
    · have hm : (macroA : ℕ) ≤ (macroB : ℕ) := by omega
      nlinarith
  let base := 2 * meshBound + depth
  let width := base + M + depth
  let B0 := max g0 (max (width + 2 * collar) (2 * (a * M)))
  have hB0 : g0 ≤ B0 := le_max_left _ _
  let sourceCount := actualSourceCarrierBound boxes 9 components Kcompact Krun
  obtain ⟨G, L, hG, hL, hfill⟩ := fill (actualCoarseChartBound 4 14 * sourceCount) B0 hB0
  let lowerGap := L + 2 * (meshBound + depth + width) + 1
  obtain ⟨pitch, clearance, gap, hgapLower, budget⟩ :=
    exists_actualSourcePacketBudget 40 terminal g0 a width collar Kcompact Krun
      (actualSourceColorBound boxes 9 components) G B0 lowerGap (by decide) hG
      ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨F⟩ := exists_regulatedFaceFamily 4 40 gap
  have hgapScale : gap ≤ 2 * F.scale := by have h := F.gap_lt_width; omega
  have hscale : meshBound ≤ F.scale := by dsimp only [lowerGap] at hgapLower; omega
  have hmarginScale : depth ≤ F.scale := by dsimp only [lowerGap] at hgapLower; omega
  have hwidthScale : width ≤ 3 * F.scale := by dsimp only [lowerGap] at hgapLower; omega
  have hexcl (x : FreeBinaryShift 4) (tag : MacroCoefficientCopy P c) (phase : Offset (boxes tag)) :
      MarkedPlaneExclusion (MacroGridFaceMarked (F.boxAt x) (boxes tag) phase (9 * F.scale) depth) := by
    apply F.macroGridFaceMarked_exclusion x (boxes tag) phase (hmesh tag) (hmacroMin tag)
    · dsimp only [lowerGap] at hgapLower
      omega
    · nlinarith
  have hdiv (tag : MacroCoefficientCopy P c) (j : Fin 4) :
      (tag.1.1.val j : ℤ) ∣ (boxes tag j : ℤ) := by
    change (tag.1.1.val j : ℤ) ∣ ((macroSideScale macroA macroB (tag.1.2 j) * tag.1.1.val j : ℕ+) : ℤ)
    simp only [PNat.mul_coe, Nat.cast_mul]
    exact dvd_mul_left _ _
  have hlarge : L ≤ gap := by dsimp only [lowerGap] at hgapLower; omega
  exact assemble (h0 := depth) (base := base) (width := width) P macroA macroB c (hweights macroA) F hexcl (fun tag => tag.1.1)
    (fun tag j => (show depth ≤ 2 * depth by omega).trans (Nat.le_of_lt (hmacroMin tag j)))
    hmesh (show 2 * meshBound ≤ base by dsimp only [base]; omega) hscale
    le_rfl le_rfl hmarginScale hdiv le_rfl le_rfl le_rfl hwidthScale budget hfill hlarge

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.hasContinuousTiling_four_of_uniformDirectionalFiller_p2mProof_20c4c4a7052f := @ContinuousRectangleTilings.hasContinuousTiling_four_of_uniformDirectionalFiller_p2mProof_20c4c4a7052f
