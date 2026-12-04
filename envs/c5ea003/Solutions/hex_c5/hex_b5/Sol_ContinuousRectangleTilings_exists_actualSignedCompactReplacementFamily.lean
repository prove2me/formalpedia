-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_actualSignedCompactReplacementFamily
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T05:01:53.802686+00:00
-- url     : https://prove2.me/submissions/e7b0cebc-922c-46fa-bb85-abb6a7666712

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
import Definitions.hex_b2.hex_c6.Def_RectangleTilingsActualAtomicStrata
import Definitions.hex_70.hex_80.Def_RectangleTilingsSparsePaletteSeparation
import Definitions.hex_8e.hex_5b.Def_RectangleTilingsActualCompactSourceBounds
import Definitions.hex_c0.hex_c7.Def_RectangleTilingsActualOrthantAggregation
import Definitions.hex_01.hex_e2.Def_RectangleTilingsProtectedPalettes
import Definitions.hex_eb.hex_fc.Def_RectangleTilingsCompactPacketReduction
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_05.hex_68.Def_RectangleTilingsGlobalRunPlacement
import Definitions.hex_6e.hex_13.Def_RectangleTilingsAssembly
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_f2.hex_0c.Def_RectangleTilingsCoarsePartition
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_7d.hex_6f.Def_RectangleTilingsFiniteInterfaceLoads
import Definitions.hex_3f.hex_db.Def_RectangleTilingsActualCarrierRouting
import Definitions.hex_8b.hex_55.Def_RectangleTilingsActualGlobalPositiveUnion
import Theorems.hex_24.hex_e7.Thm_ContinuousRectangleTilings_exists_signedFullCutCompactReduction
import Theorems.hex_37.hex_d5.Thm_ContinuousRectangleTilings_TwoAxisCondition_exists_bounded_guardedCompactInverse

/-!
# Exact compact-packet reduction

A compact carrier may be enlarged on a missed cut's own side. The
guard keeps exact orthant charges, including at literal boundary contact.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators







/-- Recentring and then returning to the actual chart transports every
fragment charge by the *same* literal translation monomial. -/
theorem orthantChargeAt_translate {d : ℕ} (P : Finset (Box d)) (g : Site d)
    (U : Finset (Site d)) (σ : Fin d → Bool) :
    orthantChargeAt P g (U.image fun u => g + u) σ =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) *
        orthantFragmentCharge P U σ := by
  classical
  have hMem (u : Site d) : InOrthantAt g σ (g + u) ↔ InCoordinateOrthant σ u := by
    simp only [InOrthantAt, add_sub_cancel_left]
  have hFilter : (U.image fun u => g + u).filter (InOrthantAt g σ) =
      (U.filter (InCoordinateOrthant σ)).image (fun u => g + u) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, hx⟩
      exact ⟨u, ⟨hu, (hMem u).mp hx⟩, rfl⟩
    · rintro ⟨u, ⟨hu, hu'⟩, rfl⟩
      exact ⟨⟨u, hu, rfl⟩, (hMem u).mpr hu'⟩
  unfold orthantChargeAt orthantFragmentCharge
  rw [hFilter, finiteRegionCharge_translate_image]

theorem orthantChargeAt_translate_box {d : ℕ} (P : Finset (Box d)) (g : Site d)
    (B : HalfOpenLatticeBox d) (σ : Fin d → Bool) :
    orthantChargeAt P g (B.translate g).finsetCells σ =
      Ideal.Quotient.mk (rectangleChargeIdeal P) (latticeMonomial g) *
        orthantFragmentCharge P B.finsetCells σ := by
  rw [HalfOpenLatticeBox.finsetCells_translate_image, orthantChargeAt_translate]

namespace HalfOpenLatticeBox











end HalfOpenLatticeBox





























theorem IsFatCompactGrid.mono {P : Finset (Box 4)} {a b : ℤ}
    {R : ↥P} {B : HalfOpenLatticeBox 4} (h : IsFatCompactGrid b R B) (hab : a ≤ b) :
    IsFatCompactGrid a R B := by
  intro i
  obtain ⟨hw, hd, hlo, hup⟩ := h i
  exact ⟨hab.trans hw, hd, fun hh => hab.trans (hlo hh), fun hh => hab.trans (hup hh)⟩





theorem HalfOpenLatticeBox.crossesZeroCount_le_three {B : HalfOpenLatticeBox 4}
    (h : ∃ j, ¬ B.CrossesZero j) : (Finset.univ.filter B.CrossesZero).card ≤ 3 := by
  obtain ⟨j, hj⟩ := h
  have hsub : Finset.univ.filter B.CrossesZero ⊆ Finset.univ.erase j := by
    intro i hi
    obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_erase.mpr ⟨fun he => hj (he ▸ hc), hi⟩
  exact (Finset.card_le_card hsub).trans (by simp [Finset.card_erase_of_mem])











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

























/-- Width and the two outer boundary gaps control both literal endpoints. -/
theorem boxEndpointsPadded_of_outer_gaps {d : ℕ} {B stratum : HalfOpenLatticeBox d}
    {padding : ℤ} (hn : B.IsNestedIn stratum)
    (hw : ∀ i, padding ≤ B.upper i - B.lower i)
    (hg : ∀ i, (B.lower i = stratum.lower i ∨ stratum.lower i + padding ≤ B.lower i) ∧
      (B.upper i = stratum.upper i ∨ B.upper i + padding ≤ stratum.upper i)) :
    BoxEndpointsPadded B stratum padding := by
  intro i
  have h := hn i
  have w := hw i
  exact ⟨⟨(hg i).1, Or.inr (by omega)⟩, ⟨Or.inr (by omega), (hg i).2⟩⟩



end ContinuousRectangleTilings

end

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



theorem exists_finiteEndpointAtom (levels : Finset ℤ) (lower upper point : ℤ)
    (hl : lower ∈ levels) (hu : upper ∈ levels) (hlp : lower ≤ point) (hpu : point < upper) :
    ∃ lo hi, FiniteEndpointAtom levels lo hi ∧ lower ≤ lo ∧ lo ≤ point ∧
      point < hi ∧ hi ≤ upper := by
  let below := levels.filter (fun z => z ≤ point)
  let above := levels.filter (fun z => point < z)
  have hbelow : below.Nonempty := ⟨lower, Finset.mem_filter.mpr ⟨hl, hlp⟩⟩
  have habove : above.Nonempty := ⟨upper, Finset.mem_filter.mpr ⟨hu, hpu⟩⟩
  let lo := below.max' hbelow
  let hi := above.min' habove
  have hlo := Finset.mem_filter.mp (Finset.max'_mem below hbelow)
  have hhi := Finset.mem_filter.mp (Finset.min'_mem above habove)
  have hlower : lower ≤ lo := Finset.le_max' below lower (Finset.mem_filter.mpr ⟨hl, hlp⟩)
  have hupper : hi ≤ upper := Finset.min'_le above upper (Finset.mem_filter.mpr ⟨hu, hpu⟩)
  refine ⟨lo, hi, ⟨hlo.1, hhi.1, by omega, ?_⟩, hlower, hlo.2, hhi.2, hupper⟩
  intro z hz hbetween
  by_cases hp : z ≤ point
  · have hle : z ≤ lo := Finset.le_max' below z (Finset.mem_filter.mpr ⟨hz, hp⟩)
    omega
  · have hle : hi ≤ z := Finset.min'_le above z (Finset.mem_filter.mpr ⟨hz, by omega⟩)
    omega



theorem FiniteEndpointAtom.width_gt_gap {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (A : ℕ)
    (center : Site d) (hA : 2 * A ≤ nearFactor) (i : Fin d) {lo hi : ℤ}
    (h : FiniteEndpointAtom (actualEndpointLevels F x A center i) lo hi) :
    (gap : ℤ) < hi - lo := by
  have hs := actualEndpointLevels_separated F x A center hA i h.lower_mem h.upper_mem (ne_of_lt h.positive)
  rw [abs_of_neg (sub_neg.mpr h.positive)] at hs
  omega

/-- The actual owner at the reference point bounds the chosen atom, even
though other nearby coarse endpoints may subdivide that owner interval. -/
theorem exists_actualEndpointAtom {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (A : ℕ) (center : Site d) (i : Fin d) :
    ∃ lo hi, FiniteEndpointAtom (actualEndpointLevels F x A center i) lo hi ∧
      (F.boxAt x center).lower i ≤ lo ∧ lo ≤ center i ∧ center i < hi ∧
        hi ≤ (F.boxAt x center).upper i := by
  have hb := nearbyAssignedBoxes_mem F x A center center (CoordinateDistLE.refl _ _)
  have hl : (F.boxAt x center).lower i ∈ actualEndpointLevels F x A center i :=
    (mem_actualEndpointLevels F x A center i _).mpr ⟨_, hb, Or.inl rfl⟩
  have hu : (F.boxAt x center).upper i ∈ actualEndpointLevels F x A center i :=
    (mem_actualEndpointLevels F x A center i _).mpr ⟨_, hb, Or.inr rfl⟩
  exact exists_finiteEndpointAtom _ _ _ _ hl hu (F.boxAt_contains x center i).1
    (F.boxAt_contains x center i).2



theorem exists_actualAtomicStratum {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d)
    (B : HalfOpenLatticeBox d) (cuts : Finset (Fin d))
    (hB : ∀ i, B.lower i < B.upper i)
    (hwidth : ∀ i, B.upper i - B.lower i ≤ 3 * (F.scale : ℤ))
    (hfree : ∀ i ∉ cuts, ∀ level ∈ actualEndpointLevels F x 3 B.lower i,
      ¬ (B.lower i < level ∧ level < B.upper i)) :
    Nonempty (ActualAtomicStratum F x B cuts) := by
  choose lo hi hatom hlo hpoint hhigh hhi using
    (fun i => exists_actualEndpointAtom F x 3 B.lower i)
  let W : HalfOpenLatticeBox d :=
    ⟨fun i => if i ∈ cuts then B.lower i else lo i,
      fun i => if i ∈ cuts then B.upper i else hi i⟩
  have hn : B.IsNestedIn W := by
    intro i
    by_cases hc : i ∈ cuts
    · simpa only [W, if_pos hc] using (show B.lower i ≤ B.lower i ∧ B.lower i ≤ B.upper i ∧
        B.upper i ≤ B.upper i from ⟨le_rfl, (hB i).le, le_rfl⟩)
    · have hg := hfree i hc (hi i) (hatom i).upper_mem
      have hh := hhigh i
      simp only [W, if_neg hc]
      exact ⟨hpoint i, (hB i).le, by omega⟩
  refine ⟨⟨W, ?_, ?_, hn, ?_⟩⟩
  · intro i hi
    simp only [W, if_pos hi, and_self]
  · intro i hi
    simpa only [W, if_neg hi] using hatom i
  · intro u hu i
    have h := hu i
    rw [abs_le]
    change -(3 * (F.scale : ℤ)) ≤ u i - B.lower i ∧ u i - B.lower i ≤ 3 * (F.scale : ℤ)
    by_cases hc : i ∈ cuts
    · simp only [W, if_pos hc] at h
      have hw := hwidth i
      constructor <;> omega
    · simp only [W, if_neg hc] at h
      have hw := (F.boxAt_width x B.lower i).2
      have hp := F.boxAt_contains x B.lower i
      have hl := hlo i
      have hh := hhi i
      constructor <;> omega







theorem exists_actualAtomicStratum_canonical {d nearFactor gap : ℕ}
    (F : RegulatedFaceFamily d nearFactor gap) (x : FreeBinaryShift d) (B : HalfOpenLatticeBox d)
    (hB : ∀ i, B.lower i < B.upper i)
    (hwidth : ∀ i, B.upper i - B.lower i ≤ 3 * (F.scale : ℤ)) :
    Nonempty (ActualAtomicStratum F x B (actualCoreCuts F x B)) := by
  apply exists_actualAtomicStratum F x B _ hB hwidth
  intro i hi level hl hcross
  exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, level, hl, hcross⟩)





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

















end ContinuousRectangleTilings

end

/-!
# Junction refinement with a proved compact inverse collar

In a missed-cut direction choose the nearer atomic boundary. The opposite
boundary is then far enough for every fixed collar. In a crossed direction
regulated separation keeps every other plane far from the whole compact
interval. This prevents a guarded compact inverse from introducing an
unrecorded actual cut.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem finiteEndpointAtom_nearest_boundary_isolates
    (levels : Finset ℤ) (lo hi lower upper : ℤ) (gap width collar : ℕ)
    (hatom : FiniteEndpointAtom levels lo hi)
    (hspan : (gap : ℤ) < hi - lo)
    (hnested : lo ≤ lower ∧ lower ≤ upper ∧ upper ≤ hi)
    (hwidth : upper - lower ≤ (width : ℤ)) (hbudget : 2 * collar + width ≤ gap)
    (hsep : ∀ a ∈ levels, ∀ b ∈ levels, a ≠ b → (gap : ℤ) < |a - b|) :
    ∃ junction ∈ levels, (junction = lo ∨ junction = hi) ∧
      ∀ level ∈ levels, level ≠ junction →
        level + (collar : ℤ) ≤ lower ∨ upper + (collar : ℤ) ≤ level := by
  have hb : 2 * (collar : ℤ) + (width : ℤ) ≤ gap := by exact_mod_cast hbudget
  have hc : (0 : ℤ) ≤ collar := Nat.cast_nonneg _
  have hw : (0 : ℤ) ≤ width := Nat.cast_nonneg _
  by_cases hnear : lower - lo ≤ hi - upper
  · refine ⟨lo, hatom.lower_mem, Or.inl rfl, ?_⟩
    intro level hlevel hne
    have hout := hatom.no_interior level hlevel
    by_cases hside : level ≤ lo
    · left
      have hs := hsep level hlevel lo hatom.lower_mem hne
      rw [abs_of_nonpos (sub_nonpos.mpr hside)] at hs
      omega
    · right
      have hfar : (collar : ℤ) ≤ hi - upper := by omega
      omega
  · refine ⟨hi, hatom.upper_mem, Or.inr rfl, ?_⟩
    intro level hlevel hne
    have hout := hatom.no_interior level hlevel
    by_cases hside : hi ≤ level
    · right
      have hs := hsep level hlevel hi hatom.upper_mem hne
      rw [abs_of_nonneg (sub_nonneg.mpr hside)] at hs
      omega
    · left
      have hfar : (collar : ℤ) ≤ lower - lo := by omega
      omega

theorem crossed_endpoint_isolates_other_levels
    (levels : Finset ℤ) (lower upper junction : ℤ) (gap width collar : ℕ)
    (hjunction : junction ∈ levels) (hcross : lower < junction ∧ junction < upper)
    (hwidth : upper - lower ≤ (width : ℤ)) (hbudget : 2 * collar + width ≤ gap)
    (hsep : ∀ a ∈ levels, ∀ b ∈ levels, a ≠ b → (gap : ℤ) < |a - b|) :
    ∀ level ∈ levels, level ≠ junction →
      level + (collar : ℤ) ≤ lower ∨ upper + (collar : ℤ) ≤ level := by
  intro level hl hn
  have hs := hsep level hl junction hjunction hn
  have hb : 2 * (collar : ℤ) + (width : ℤ) ≤ gap := by exact_mod_cast hbudget
  have hc : (0 : ℤ) ≤ collar := Nat.cast_nonneg _
  rcases lt_or_gt_of_ne hn with h | h
  · rw [abs_of_neg (sub_neg.mpr h)] at hs
    exact Or.inl (by omega)
  · rw [abs_of_pos (sub_pos.mpr h)] at hs
    exact Or.inr (by omega)





end ContinuousRectangleTilings

end

/-!
# Orthant identities preserve the complete actual owner vector

An actual owner can contain several orthants of an auxiliary junction.
If the work box meets no other actual endpoint plane, ownership is constant
on each work-box orthant. Summing all such orthants therefore preserves
each actual owner's charge, without requiring an owner to be one orthant.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical



theorem inOrthantAt_iff_eq_junctionOrthant {d : ℕ}
    (g u : Site d) (σ : Fin d → Bool) :
    InOrthantAt g σ u ↔ σ = junctionOrthant g u := by
  constructor
  · intro h
    funext i
    have hi := h i
    change (if σ i then 0 ≤ u i - g i else u i - g i < 0) at hi
    by_cases hp : g i ≤ u i
    · have hs : σ i = true := by
        cases hs : σ i with
        | false => simp only [hs, Bool.false_eq_true, if_false] at hi; omega
        | true => rfl
      simp [junctionOrthant, hs, hp]
    · have hs : σ i = false := by
        cases hs : σ i with
        | false => rfl
        | true => simp only [hs, if_true] at hi; omega
      simp [junctionOrthant, hs, hp]
  · rintro rfl i
    change if decide (g i ≤ u i) then 0 ≤ u i - g i else u i - g i < 0
    by_cases hp : g i ≤ u i
    · simp [hp]
    · simp [hp]; omega

theorem sum_orthantChargeAt {d : ℕ} (P : Finset (Box d)) (g : Site d)
    (U : Finset (Site d)) :
    (∑ σ : Fin d → Bool, orthantChargeAt P g U σ) = finiteRegionCharge P U := by
  unfold orthantChargeAt finiteRegionCharge
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  simp only [inOrthantAt_iff_eq_junctionOrthant, Finset.sum_ite_eq', Finset.mem_univ, if_true]



theorem ActualJunctionWorkBox.owner_eq_of_same_orthant {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {A : ℕ} {anchor g : Site d} {W : HalfOpenLatticeBox d}
    (h : ActualJunctionWorkBox F x A anchor g W)
    {u v : Site d} (hu : u ∈ W.cells) (hv : v ∈ W.cells)
    (hs : junctionOrthant g u = junctionOrthant g v) :
    F.boxAt x u = F.boxAt x v := by
  have hown := F.boxAt_contains x u
  have hchart := nearbyAssignedBoxes_mem F x A anchor u (h.1 u hu)
  have hvown : v ∈ (F.boxAt x u).cells := by
    intro i
    have hl : (F.boxAt x u).lower i ∈ actualEndpointLevels F x A anchor i :=
      (mem_actualEndpointLevels F x A anchor i _).mpr ⟨_, hchart, Or.inl rfl⟩
    have hh : (F.boxAt x u).upper i ∈ actualEndpointLevels F x A anchor i :=
      (mem_actualEndpointLevels F x A anchor i _).mpr ⟨_, hchart, Or.inr rfl⟩
    have hs' : (g i ≤ u i) ↔ (g i ≤ v i) := by
      have he := congrFun hs i
      simpa only [junctionOrthant, decide_eq_decide] using he
    have hui := hu i
    have hvi := hv i
    have hoi := hown i
    constructor
    · by_cases he : (F.boxAt x u).lower i = g i
      · rw [he]
        exact hs'.mp (he ▸ hoi.1)
      · rcases h.2 i _ hl he with hlo | hlo <;> omega
    · by_cases he : (F.boxAt x u).upper i = g i
      · rw [he]
        have hn : ¬ g i ≤ u i := by omega
        have hn' : ¬ g i ≤ v i := fun hv' => hn (hs'.mpr hv')
        omega
      · rcases h.2 i _ hh he with hhi | hhi <;> omega
  exact (F.boxAt_agrees_on_box x hvown).symm



theorem ActualJunctionWorkBox.owner_iff_workOrthantHasOwner {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {A : ℕ} {anchor g : Site d} {W : HalfOpenLatticeBox d}
    (h : ActualJunctionWorkBox F x A anchor g W)
    {u : Site d} (hu : u ∈ W.cells) (σ : Fin d → Bool)
    (hs : InOrthantAt g σ u) (H : HalfOpenLatticeBox d) :
    F.boxAt x u = H ↔ workOrthantHasOwner F x W g σ H := by
  constructor
  · intro he
    exact ⟨u, hu, hs, he⟩
  · rintro ⟨v, hv, hvσ, hvH⟩
    have he : junctionOrthant g u = junctionOrthant g v :=
      ((inOrthantAt_iff_eq_junctionOrthant g u σ).mp hs).symm.trans
        ((inOrthantAt_iff_eq_junctionOrthant g v σ).mp hvσ)
    exact (h.owner_eq_of_same_orthant hu hv he).trans hvH

theorem ActualJunctionWorkBox.owner_vector_eq_orthant_sum {d nearFactor gap : ℕ}
    {F : RegulatedFaceFamily d nearFactor gap} {x : FreeBinaryShift d}
    {A : ℕ} {anchor g : Site d} {W : HalfOpenLatticeBox d}
    (h : ActualJunctionWorkBox F x A anchor g W)
    (P : Finset (Box d)) (U : Finset (Site d))
    (hU : ∀ u ∈ U, u ∈ W.cells) (H : HalfOpenLatticeBox d) :
    actualCarrierVector F x P U H =
      ∑ σ : Fin d → Bool, if workOrthantHasOwner F x W g σ H then
        orthantChargeAt P g U σ else 0 := by
  unfold actualCarrierVector
  rw [← sum_orthantChargeAt P g (actualCarrierFragment F x U H)]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases ho : workOrthantHasOwner F x W g σ H
  · rw [if_pos ho]
    unfold orthantChargeAt
    apply congrArg (finiteRegionCharge P)
    ext u
    simp only [actualCarrierFragment, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hu, _⟩, hs⟩
      exact ⟨hu, hs⟩
    · rintro ⟨hu, hs⟩
      exact ⟨⟨hu, (h.owner_iff_workOrthantHasOwner (hU u hu) σ hs H).mpr ho⟩, hs⟩
  · rw [if_neg ho]
    have he : (actualCarrierFragment F x U H).filter (InOrthantAt g σ) = ∅ := by
      ext u
      simp only [actualCarrierFragment, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hu, huH⟩, hs⟩
      exact ho ((h.owner_iff_workOrthantHasOwner (hU u hu) σ hs H).mp huH)
    simp only [orthantChargeAt, he, finiteRegionCharge, Finset.sum_empty]

/-- Any literal orthant charge replacement supported in the same genuine
work box preserves the entire actual owner vector, with multiplicities. -/
theorem ActualJunctionWorkBox.sum_owner_vector_eq_of_orthants
    {d nearFactor gap : ℕ} {F : RegulatedFaceFamily d nearFactor gap}
    {x : FreeBinaryShift d} {A : ℕ} {anchor g : Site d} {W : HalfOpenLatticeBox d}
    (h : ActualJunctionWorkBox F x A anchor g W)
    (P : Finset (Box d)) {ι : Type*} (S : Finset ι) (V : ι → Finset (Site d))
    (U : Finset (Site d)) (positive : Bool)
    (hV : ∀ j ∈ S, ∀ u ∈ V j, u ∈ W.cells)
    (hU : ∀ u ∈ U, u ∈ W.cells)
    (he : ∀ σ, (∑ j ∈ S, orthantChargeAt P g (V j) σ) =
      if positive then orthantChargeAt P g U σ else -orthantChargeAt P g U σ)
    (H : HalfOpenLatticeBox d) :
    (∑ j ∈ S, actualCarrierVector F x P (V j) H) =
      if positive then actualCarrierVector F x P U H else -actualCarrierVector F x P U H := by
  simp_rw [h.owner_vector_eq_orthant_sum P U hU H]
  have hsum : (∑ j ∈ S, actualCarrierVector F x P (V j) H) =
      ∑ σ : Fin d → Bool, if workOrthantHasOwner F x W g σ H then
        (∑ j ∈ S, orthantChargeAt P g (V j) σ) else 0 := by
    calc
      _ = ∑ j ∈ S, ∑ σ : Fin d → Bool,
          if workOrthantHasOwner F x W g σ H then orthantChargeAt P g (V j) σ else 0 := by
            apply Finset.sum_congr rfl
            intro j hj
            exact h.owner_vector_eq_orthant_sum P (V j) (hV j hj) H
      _ = _ := by rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro σ _; split_ifs <;> simp
  rw [hsum]
  simp_rw [he]
  cases positive
  · simp only [Bool.false_eq_true, if_false]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro σ _
    split_ifs <;> simp
  · simp only [if_true]



end ContinuousRectangleTilings

end

/-!
# Uniform signed compact reduction for the actual owner vector

The input may meet all four auxiliary cuts or miss a cut. The former
uses full-cut reduction and the latter a guarded fat inverse. Either
sign is represented by a uniformly bounded positive indexed family,
all of whose members miss at least one cut. Multiplicity is retained.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_signedCompactReduction {P : Finset (Box 4)}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (depth : ℤ) (bound : ℕ) (collar : ℤ), a ≤ depth ∧ 0 < collar ∧
      ∀ (C : HalfOpenLatticeBox 4) (R : ↥P) (positive : Bool),
      IsFatCompactGrid depth R C →
      ∃ (I : Type) (S : Finset I) (B : I → HalfOpenLatticeBox 4) (tile : I → ↥P),
        S.card ≤ bound ∧
        (∀ D ∈ S, (B D).IsNestedIn (compactPacketWorkBox C collar) ∧
          IsFatCompactGrid a (tile D) (B D) ∧ (∃ j, ¬ (B D).CrossesZero j)) ∧
        ∀ σ, (∑ D ∈ S, orthantFragmentCharge P (B D).finsetCells σ) =
          if positive then orthantFragmentCharge P C.finsetCells σ
          else -orthantFragmentCharge P C.finsetCells σ := by
  obtain ⟨fd, fb, fc, hfd, hfc, full⟩ :=
    exists_signedFullCutCompactReduction hV hP M hMpos hM a ha haM
  have hg (j : Fin 4) := hP.exists_bounded_guardedCompactInverse M hMpos hM j a ha haM
  choose gd gb gc hgd hgc guarded using hg
  let depth := max a (max fd (∑ j : Fin 4, gd j))
  let bound := 1 + fb + ∑ j : Fin 4, gb j
  let collar := fc + ∑ j : Fin 4, gc j
  have had : a ≤ depth := le_max_left _ _
  have hfd' : fd ≤ depth := (le_max_left _ _).trans (le_max_right _ _)
  have hgd' (j : Fin 4) : gd j ≤ depth :=
    (Finset.single_le_sum (fun k _ => ha.le.trans (hgd k)) (Finset.mem_univ j)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hfc' : fc ≤ collar := by
    have h := Finset.sum_nonneg (fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => (hgc j).le)
    dsimp only [collar]
    omega
  have hgc' (j : Fin 4) : gc j ≤ collar := by
    have h := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) => (hgc k).le)
      (Finset.mem_univ j)
    dsimp only [collar]
    omega
  have hc : 0 < collar := hfc.trans_le hfc'
  refine ⟨depth, bound, collar, had, hc, ?_⟩
  intro C R positive hC
  have hCa : IsFatCompactGrid a R C := hC.mono had
  have hdiv (i : Fin 4) := (hC i).2.1
  by_cases hall : ∀ i, C.CrossesZero i
  · have hdeep (i : Fin 4) : fd ≤ -C.lower i ∧ fd ≤ C.upper i := by
      have hi := hall i
      have hl := (hC i).2.2.1 (ne_of_lt hi.1)
      have hu := (hC i).2.2.2 (ne_of_gt hi.2)
      rw [abs_of_neg hi.1] at hl
      rw [abs_of_pos hi.2] at hu
      constructor <;> omega
    obtain ⟨I, S, B, tile, hcard, hboxes, hcharge⟩ := full C R positive hdeep hdiv
    refine ⟨I, S, B, tile, ?_, ?_, hcharge⟩
    · dsimp only [bound]; omega
    · intro D hD
      obtain ⟨hfat, hmiss, hb⟩ := hboxes D hD
      refine ⟨?_, hfat, hmiss⟩
      intro i
      have he := hb i
      have hw := (hfat i).1
      change C.lower i - collar ≤ (B D).lower i ∧ (B D).lower i ≤ (B D).upper i ∧
        (B D).upper i ≤ C.upper i + collar
      constructor
      · omega
      · constructor <;> omega
  · obtain ⟨j, hj⟩ := not_forall.mp hall
    cases hp : positive
    · have hdeep (i : Fin 4) : gd j ≤ C.upper i - C.lower i ∧
          (C.CrossesZero i → gd j ≤ -C.lower i ∧ gd j ≤ C.upper i) ∧
          (C.lower i ≠ 0 → a ≤ |C.lower i|) ∧ (C.upper i ≠ 0 → a ≤ |C.upper i|) := by
        refine ⟨(hgd' j).trans (hC i).1, ?_, (hCa i).2.2⟩
        intro hi
        have hl := (hC i).2.2.1 (ne_of_lt hi.1)
        have hu := (hC i).2.2.2 (ne_of_gt hi.2)
        rw [abs_of_neg hi.1] at hl
        rw [abs_of_pos hi.2] at hu
        have hdj := hgd' j
        constructor <;> omega
      obtain ⟨W, S, B, hn, _, _, _, hcol, hcard, _, _, hboxes, hcharge⟩ :=
        guarded j C R hj hdeep hdiv
      refine ⟨AnchoredBox P, S, B, AnchoredBox.tile, ?_, ?_, ?_⟩
      · have hh := Finset.single_le_sum (fun k (_ : k ∈ (Finset.univ : Finset (Fin 4))) =>
            Nat.zero_le (gb k)) (Finset.mem_univ j)
        dsimp only [bound]; omega
      · intro D hD
        obtain ⟨hb, hmiss, hfat⟩ := hboxes D hD
        refine ⟨?_, hfat, j, hmiss⟩
        intro i
        have hbi := hb i
        have hci := hcol i
        have hgi := hgc' j
        change C.lower i - collar ≤ (B D).lower i ∧ (B D).lower i ≤ (B D).upper i ∧
          (B D).upper i ≤ C.upper i + collar
        constructor
        · omega
        · exact ⟨hbi.2.1, by omega⟩
      · simpa only [Bool.false_eq_true, if_false] using hcharge
    · refine ⟨Unit, {()}, fun _ => C, fun _ => R, ?_, ?_, ?_⟩
      · simp only [Finset.card_singleton]
        dsimp only [bound]
        omega
      · intro D _
        refine ⟨?_, hCa, j, hj⟩
        intro i
        have hw := (hCa i).1
        change C.lower i - collar ≤ C.lower i ∧ C.lower i ≤ C.upper i ∧ C.upper i ≤ C.upper i + collar
        constructor
        · omega
        · constructor <;> omega
      · intro σ
        simp only [Finset.sum_singleton, if_true]

/-- Physical signed compact reduction with exact equality for every actual
coarse owner, including owners that contain several auxiliary orthants. -/
theorem exists_signedCompactReductionAt_actualOwners {P : Finset (Box 4)}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (depth : ℤ) (bound : ℕ) (collar : ℤ), a ≤ depth ∧ 0 < collar ∧
      ∀ (nearFactor gap : ℕ) (F : RegulatedFaceFamily 4 nearFactor gap)
      (x : FreeBinaryShift 4) (A : ℕ) (anchor g : Site 4)
      (C : HalfOpenLatticeBox 4) (R : ↥P) (positive : Bool),
      IsFatCompactGrid depth R (C.translate (-g)) →
      ActualJunctionWorkBox F x A anchor g (compactPacketWorkBox C collar) →
      ∃ (I : Type) (S : Finset I) (B : I → HalfOpenLatticeBox 4) (tile : I → ↥P),
        S.card ≤ bound ∧
        (∀ D ∈ S, (B D).IsNestedIn (compactPacketWorkBox C collar) ∧
          IsFatCompactGrid a (tile D) ((B D).translate (-g)) ∧
          (∃ j, ¬ ((B D).translate (-g)).CrossesZero j)) ∧
        ∀ H, (∑ D ∈ S, actualCarrierVector F x P (B D).finsetCells H) =
          if positive then actualCarrierVector F x P C.finsetCells H
          else -actualCarrierVector F x P C.finsetCells H := by
  obtain ⟨depth, bound, collar, hdepth, hcollar, reduce⟩ :=
    exists_signedCompactReduction hV hP M hMpos hM a ha haM
  refine ⟨depth, bound, collar, hdepth, hcollar, ?_⟩
  intro nf gap F x A anchor g C R positive hfat hwork
  let C₀ := C.translate (-g)
  obtain ⟨I, S, B, tile, hcard, hboxes, hcharge⟩ := reduce C₀ R positive hfat
  have hcancel (D : HalfOpenLatticeBox 4) : (D.translate g).translate (-g) = D := by
    apply HalfOpenLatticeBox.ext <;> funext i <;> simp [HalfOpenLatticeBox.translate]
  have hCeq : C₀.translate g = C := by
    apply HalfOpenLatticeBox.ext <;> funext i <;> simp [C₀, HalfOpenLatticeBox.translate]
  let B' := fun D => (B D).translate g
  have hnest (D : I) (hD : D ∈ S) : (B' D).IsNestedIn (compactPacketWorkBox C collar) := by
    intro i
    have hb := (hboxes D hD).1 i
    simp only [B', C₀, compactPacketWorkBox, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply] at hb ⊢
    constructor
    · omega
    · constructor <;> omega
  have hCnest : C.IsNestedIn (compactPacketWorkBox C collar) := by
    intro i
    have hw := (hfat i).1
    change depth ≤ (-g i + C.upper i) - (-g i + C.lower i) at hw
    change C.lower i - collar ≤ C.lower i ∧ C.lower i ≤ C.upper i ∧ C.upper i ≤ C.upper i + collar
    constructor
    · omega
    · constructor <;> omega
  have hphysical (σ : Fin 4 → Bool) :
      (∑ D ∈ S, orthantChargeAt P g (B' D).finsetCells σ) =
        if positive then orthantChargeAt P g C.finsetCells σ else -orthantChargeAt P g C.finsetCells σ := by
    change (∑ D ∈ S, orthantChargeAt P g ((B D).translate g).finsetCells σ) = _
    simp_rw [orthantChargeAt_translate_box]
    rw [← hCeq, orthantChargeAt_translate_box, ← Finset.mul_sum, hcharge σ]
    cases positive
    · exact mul_neg _ _
    · rfl
  refine ⟨I, S, B', tile, hcard, ?_, ?_⟩
  · intro D hD
    exact ⟨hnest D hD, by simpa only [B', hcancel] using (hboxes D hD).2⟩
  · intro H
    exact hwork.sum_owner_vector_eq_of_orthants P S (fun D => (B' D).finsetCells)
      C.finsetCells positive
      (fun D hD u hu => ((compactPacketWorkBox C collar).mem_finsetCells_iff u).mp
        ((hnest D hD).finsetCells_subset hu))
      (fun u hu => ((compactPacketWorkBox C collar).mem_finsetCells_iff u).mp
        (hCnest.finsetCells_subset hu)) hphysical H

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









/-- Each inverse component's complete radius-three atlas is contained in
the radius-five source atlas; this is derived from its literal collar. -/
theorem compactComponent_atlas_subset {nearFactor gap width : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C B : HalfOpenLatticeBox 4) (collar : ℤ) (hc : 0 ≤ collar)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar)) (i : Fin 4) :
    actualEndpointLevels F x 3 B.lower i ⊆ actualEndpointLevels F x 5 C.lower i :=
  actualEndpointLevels_recenter F x B.lower C.lower
    (compactPacketComponent_lower_near_core F C B width collar hc hwidth hbudget hn) i

end ContinuousRectangleTilings

end

/-!
# Actual endpoint refinement of signed compact inverse families

The junction is selected from the genuine enlarged coarse endpoint atlas.
All other planes are outside the entire reserved inverse collar. Thus an
inverse component has at most three actual cuts and inherits the fixed
endpoint padding needed for its own actual atomic stratum.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped Classical

theorem exists_actualCompactAtlasJunction {nearFactor gap width reserve A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C : HalfOpenLatticeBox 4) (hC : ∀ i, C.lower i < C.upper i)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hnear : 2 * A ≤ nearFactor) (hbudget : 2 * reserve + width ≤ gap) :
    ∃ g : Site 4, (∀ i, g i ∈ actualEndpointLevels F x A C.lower i) ∧
      ∀ i level, level ∈ actualEndpointLevels F x A C.lower i → level ≠ g i →
        level + (reserve : ℤ) ≤ C.lower i ∨ C.upper i + (reserve : ℤ) ≤ level := by
  have hex (i : Fin 4) : ∃ g ∈ actualEndpointLevels F x A C.lower i,
      ∀ level ∈ actualEndpointLevels F x A C.lower i, level ≠ g →
        level + (reserve : ℤ) ≤ C.lower i ∨ C.upper i + (reserve : ℤ) ≤ level := by
    have hsep : ∀ a ∈ actualEndpointLevels F x A C.lower i,
        ∀ b ∈ actualEndpointLevels F x A C.lower i, a ≠ b → (gap : ℤ) < |a - b| :=
      fun _ ha _ hb hn => actualEndpointLevels_separated F x A C.lower hnear i ha hb hn
    by_cases hc : ∃ g ∈ actualEndpointLevels F x A C.lower i, C.lower i < g ∧ g < C.upper i
    · obtain ⟨g, hg, hgc⟩ := hc
      exact ⟨g, hg, crossed_endpoint_isolates_other_levels _ _ _ g gap width reserve hg hgc
        (hwidth i) hbudget hsep⟩
    · obtain ⟨lo, hi, hatom, hlo, hlp, hph, hhi⟩ := exists_actualEndpointAtom F x A C.lower i
      have hUpper : C.upper i ≤ hi := by
        by_contra hn
        exact hc ⟨hi, hatom.upper_mem, hph, by omega⟩
      obtain ⟨g, hg, _, hf⟩ := finiteEndpointAtom_nearest_boundary_isolates
        _ lo hi (C.lower i) (C.upper i) gap width reserve hatom
        (hatom.width_gt_gap F x A C.lower hnear i) ⟨hlp, (hC i).le, hUpper⟩
        (hwidth i) hbudget hsep
      exact ⟨g, hg, hf⟩
  choose g hg hf using hex
  exact ⟨g, hg, hf⟩

theorem actualCompactAtlasJunction_workBox {nearFactor gap width reserve A : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C : HalfOpenLatticeBox 4) (g : Site 4) (collar : ℤ)
    (hA : 2 ≤ A) (_hc : 0 ≤ collar) (hreserve : collar ≤ (reserve : ℤ))
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : 2 * reserve + width ≤ gap)
    (hf : ∀ i level, level ∈ actualEndpointLevels F x A C.lower i → level ≠ g i →
      level + (reserve : ℤ) ≤ C.lower i ∨ C.upper i + (reserve : ℤ) ≤ level) :
    ActualJunctionWorkBox F x A C.lower g (compactPacketWorkBox C collar) := by
  constructor
  · intro u hu i
    have hi := hu i
    change C.lower i - collar ≤ u i ∧ u i < C.upper i + collar at hi
    have hw := hwidth i
    have hb : 2 * (reserve : ℤ) + (width : ℤ) ≤ (gap : ℤ) := by exact_mod_cast hbudget
    have hgap : (gap : ℤ) ≤ 2 * (F.scale : ℤ) := by
      have hh : gap ≤ 2 * F.scale := by have hh := F.gap_lt_width; omega
      exact_mod_cast hh
    have hA' : (2 : ℤ) ≤ A := by exact_mod_cast hA
    have hs : (0 : ℤ) ≤ F.scale := Nat.cast_nonneg _
    have he : 2 * (F.scale : ℤ) ≤ (A : ℤ) * (F.scale : ℤ) := by nlinarith
    have hwp : (0 : ℤ) ≤ width := Nat.cast_nonneg _
    rw [abs_le]
    change -((A : ℤ) * (F.scale : ℤ)) ≤ u i - C.lower i ∧
      u i - C.lower i ≤ (A : ℤ) * (F.scale : ℤ)
    constructor <;> omega
  · intro i level hl hn
    rcases hf i level hl hn with h | h
    · left
      change level ≤ C.lower i - collar
      omega
    · right
      change C.upper i + collar ≤ level
      omega

theorem isFatCompactGrid_translate_of_atlas_avoidance {nearFactor gap A : ℕ}
    {P : Finset (Box 4)} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C : HalfOpenLatticeBox 4) (R : ↥P) (g : Site 4) (depth : ℤ)
    (hg : ∀ i, g i ∈ actualEndpointLevels F x A C.lower i)
    (hwidth : ∀ i, depth ≤ C.upper i - C.lower i)
    (hdiv : ∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i)
    (havoid : ∀ i level, level ∈ actualEndpointLevels F x A C.lower i →
      depth ≤ |C.lower i - level| ∧ depth ≤ |C.upper i - level|) :
    IsFatCompactGrid depth R (C.translate (-g)) := by
  intro i
  have ha := havoid i (g i) (hg i)
  have he : (C.translate (-g)).upper i - (C.translate (-g)).lower i = C.upper i - C.lower i := by
    simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
    ring
  rw [he]
  refine ⟨hwidth i, hdiv i, ?_, ?_⟩
  · intro _
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply, ← sub_eq_neg_add] using ha.1
  · intro _
    simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply, ← sub_eq_neg_add] using ha.2

theorem compactInverseComponent_actual_cuts_subset {nearFactor gap width : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C B : HalfOpenLatticeBox 4) (g : Site 4) (collar : ℤ) (hc : 0 ≤ collar)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar))
    (hf : ∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i → level ≠ g i →
      level + collar ≤ C.lower i ∨ C.upper i + collar ≤ level) :
    actualCoreCuts F x B ⊆ Finset.univ.filter (B.translate (-g)).CrossesZero := by
  intro i hi
  obtain ⟨_, level, hl, hcross⟩ := Finset.mem_filter.mp hi
  have hl' := compactComponent_atlas_subset F x C B collar hc hwidth hbudget hn i hl
  have he : level = g i := by
    by_contra hne
    have hb := hn i
    rcases hf i level hl' hne with h | h <;>
      simp only [compactPacketWorkBox] at hb <;> omega
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  simp only [HalfOpenLatticeBox.CrossesZero, HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
  constructor <;> omega

theorem compactInverseComponent_actual_cuts_card_le_three {nearFactor gap width : ℕ}
    (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C B : HalfOpenLatticeBox 4) (g : Site 4) (collar : ℤ) (hc : 0 ≤ collar)
    (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar))
    (hf : ∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i → level ≠ g i →
      level + collar ≤ C.lower i ∨ C.upper i + collar ≤ level)
    (hmiss : ∃ j, ¬ (B.translate (-g)).CrossesZero j) :
    (actualCoreCuts F x B).card ≤ 3 :=
  (Finset.card_le_card (compactInverseComponent_actual_cuts_subset F x C B g collar hc hwidth hbudget hn hf)).trans
    (HalfOpenLatticeBox.crossesZeroCount_le_three hmiss)

/-- Literal contact with the selected plane is retained. Every positive
endpoint gap, including against foreign actual planes, is at least `a`. -/
theorem compactInverseComponent_actual_endpoint_padding {nearFactor gap width reserve : ℕ}
    {P : Finset (Box 4)} (F : RegulatedFaceFamily 4 nearFactor gap) (x : FreeBinaryShift 4)
    (C B : HalfOpenLatticeBox 4) (g : Site 4) (R : ↥P) (collar a : ℤ)
    (hc : 0 ≤ collar) (ha : 0 ≤ a) (hwidth : ∀ i, C.upper i - C.lower i ≤ (width : ℤ))
    (hbudget : (width : ℤ) + collar ≤ (gap : ℤ))
    (hn : B.IsNestedIn (compactPacketWorkBox C collar))
    (hfat : IsFatCompactGrid a R (B.translate (-g)))
    (hreserve : collar + a ≤ (reserve : ℤ))
    (hf : ∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i → level ≠ g i →
      level + (reserve : ℤ) ≤ C.lower i ∨ C.upper i + (reserve : ℤ) ≤ level) :
    ∀ i level, level ∈ actualEndpointLevels F x 3 B.lower i →
      (B.lower i = level ∨ a ≤ |B.lower i - level|) ∧
        (B.upper i = level ∨ a ≤ |B.upper i - level|) := by
  intro i level hl
  have hl' := compactComponent_atlas_subset F x C B collar hc hwidth hbudget hn i hl
  by_cases he : level = g i
  · subst level
    have hp := (hfat i).2.2
    constructor
    · by_cases hz : B.lower i = g i
      · exact Or.inl hz
      · right
        have hh : (B.translate (-g)).lower i ≠ 0 := by
          simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
          omega
        simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply, ← sub_eq_neg_add] using hp.1 hh
    · by_cases hz : B.upper i = g i
      · exact Or.inl hz
      · right
        have hh : (B.translate (-g)).upper i ≠ 0 := by
          simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
          omega
        simpa only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply, ← sub_eq_neg_add] using hp.2 hh
  · have hb := hn i
    change C.lower i - collar ≤ B.lower i ∧ B.lower i ≤ B.upper i ∧ B.upper i ≤ C.upper i + collar at hb
    rcases hf i level hl' he with hf | hf
    · constructor <;> right <;> rw [abs_of_nonneg (by omega)] <;> omega
    · constructor <;> right <;> rw [abs_of_nonpos (by omega)] <;> omega

theorem ActualAtomicStratum.source_endpoints_padded_of_zero_or_avoidance
    {nearFactor gap : ℕ} {F : RegulatedFaceFamily 4 nearFactor gap}
    {x : FreeBinaryShift 4} {B : HalfOpenLatticeBox 4} {cuts : Finset (Fin 4)}
    (S : ActualAtomicStratum F x B cuts) (padding : ℤ)
    (hwidth : ∀ i, padding ≤ B.upper i - B.lower i)
    (havoid : ∀ i level, level ∈ actualEndpointLevels F x 3 B.lower i →
      (B.lower i = level ∨ padding ≤ |B.lower i - level|) ∧
        (B.upper i = level ∨ padding ≤ |B.upper i - level|)) :
    BoxEndpointsPadded B S.box padding := by
  apply boxEndpointsPadded_of_outer_gaps S.nested hwidth
  intro i
  by_cases hi : i ∈ cuts
  · exact ⟨Or.inl (S.cut_interval i hi).1.symm, Or.inl (S.cut_interval i hi).2.symm⟩
  · have hl := (havoid i _ (S.free_atom i hi).lower_mem).1
    have hu := (havoid i _ (S.free_atom i hi).upper_mem).2
    have hn := S.nested i
    constructor
    · rcases hl with he | hl
      · exact Or.inl he
      · right
        rw [abs_of_nonneg (by omega)] at hl
        omega
    · rcases hu with he | hu
      · exact Or.inl he
      · right
        rw [abs_of_nonpos (by omega)] at hu
        omega

end ContinuousRectangleTilings

end

/-!
# Actual uniformly bounded positive compact replacement families

Every geometric premise for compact inverse reduction is derived from
the source's genuine radius-five endpoint atlas. The resulting components
have at most three actual cuts, their own genuine padded atomic strata,
and exactly the signed source vector at every actual coarse owner.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem exists_actualSignedCompactReplacementFamily_p2mProof_3414d6144a4a {P : Finset (Box 4)}
    (hV : VolumeGCDOne P) (hP : TwoAxisCondition P)
    (M : ℕ) (hMpos : 0 < M) (hM : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℕ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) (a : ℤ) 1) :
    ∃ depth bound collar : ℕ, a ≤ depth ∧ 0 < collar ∧
      ∀ (nearFactor gap width : ℕ) (F : RegulatedFaceFamily 4 nearFactor gap)
      (x : FreeBinaryShift 4) (C : HalfOpenLatticeBox 4) (R : ↥P) (positive : Bool),
      10 ≤ nearFactor → 2 * (collar + a) + width ≤ gap →
      (∀ i, (depth : ℤ) ≤ C.upper i - C.lower i ∧ C.upper i - C.lower i ≤ (width : ℤ)) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      (∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i →
        (depth : ℤ) ≤ |C.lower i - level| ∧ (depth : ℤ) ≤ |C.upper i - level|) →
      ∃ (g : Site 4) (I : Type) (S : Finset I) (B : I → HalfOpenLatticeBox 4) (tile : I → ↥P),
        S.card ≤ bound ∧
        (∀ D ∈ S, (B D).IsNestedIn (compactPacketWorkBox C (collar : ℤ)) ∧
          IsFatCompactGrid (a : ℤ) (tile D) ((B D).translate (-g)) ∧
          (actualCoreCuts F x (B D)).card ≤ 3 ∧
          (∀ i, (a : ℤ) ≤ (B D).upper i - (B D).lower i ∧
            (B D).upper i - (B D).lower i ≤ ((width + 2 * collar : ℕ) : ℤ)) ∧
          (∀ i level, level ∈ actualEndpointLevels F x 3 (B D).lower i →
            ((B D).lower i = level ∨ (a : ℤ) ≤ |(B D).lower i - level|) ∧
              ((B D).upper i = level ∨ (a : ℤ) ≤ |(B D).upper i - level|)) ∧
          FiniteRegionTiling P (B D).finsetCells ∧
          ∃ T : ActualAtomicStratum F x (B D) (actualCoreCuts F x (B D)),
            BoxEndpointsPadded (B D) T.box (a : ℤ)) ∧
        ∀ H, (∑ D ∈ S, actualCarrierVector F x P (B D).finsetCells H) =
          if positive then actualCarrierVector F x P C.finsetCells H
          else -actualCarrierVector F x P C.finsetCells H := by
  have haZ : (0 : ℤ) < a := by exact_mod_cast ha
  obtain ⟨d, bound, c, hd, hc, reduce⟩ :=
    exists_signedCompactReductionAt_actualOwners hV hP M hMpos hM (a : ℤ) haZ haM
  have hd0 : 0 ≤ d := haZ.le.trans hd
  have hdNat : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd0
  have hcNat : (c.toNat : ℤ) = c := Int.toNat_of_nonneg hc.le
  refine ⟨d.toNat, bound, c.toNat, ?_, ?_, ?_⟩
  · exact_mod_cast (show (a : ℤ) ≤ (d.toNat : ℤ) by rwa [hdNat])
  · exact_mod_cast (show (0 : ℤ) < (c.toNat : ℤ) by rwa [hcNat])
  · intro nf gap width F x C R positive hnear hbudget hwidth hdiv havoid
    have hpos (i : Fin 4) : C.lower i < C.upper i := by
      have hi := (hwidth i).1
      rw [hdNat] at hi
      omega
    obtain ⟨g, hg, hf⟩ := exists_actualCompactAtlasJunction (A := 5) F x C hpos
      (fun i => (hwidth i).2) hnear hbudget
    have hwork := actualCompactAtlasJunction_workBox (A := 5) F x C g c (by decide) hc.le
      (show c ≤ ((c.toNat + a : ℕ) : ℤ) by rw [Nat.cast_add, hcNat]; omega)
      (fun i => (hwidth i).2) hbudget hf
    have hfat : IsFatCompactGrid d R (C.translate (-g)) := by
      apply isFatCompactGrid_translate_of_atlas_avoidance F x C R g d hg
      · intro i
        simpa only [hdNat] using (hwidth i).1
      · exact hdiv
      · intro i level hl
        simpa only [hdNat] using havoid i level hl
    obtain ⟨I, S, B, tile, hcard, hboxes, hvector⟩ := reduce nf gap F x 5 C.lower g C R positive hfat hwork
    have hsmallBudget : (width : ℤ) + c ≤ (gap : ℤ) := by
      have hb : 2 * ((c.toNat : ℤ) + (a : ℤ)) + (width : ℤ) ≤ (gap : ℤ) := by exact_mod_cast hbudget
      rw [hcNat] at hb
      omega
    have hf' : ∀ i level, level ∈ actualEndpointLevels F x 5 C.lower i → level ≠ g i →
        level + c ≤ C.lower i ∨ C.upper i + c ≤ level := by
      intro i level hl hn
      have hh := hf i level hl hn
      simp only [Nat.cast_add, hcNat] at hh
      rcases hh with hh | hh
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    refine ⟨g, I, S, B, tile, hcard, ?_, hvector⟩
    intro D hD
    obtain ⟨hn, hfatD, hmiss⟩ := hboxes D hD
    have hphysical (i : Fin 4) :
        (a : ℤ) ≤ (B D).upper i - (B D).lower i ∧
        ((tile D).val i : ℤ) ∣ (B D).upper i - (B D).lower i := by
      have hh := hfatD i
      have he : ((B D).translate (-g)).upper i - ((B D).translate (-g)).lower i =
          (B D).upper i - (B D).lower i := by
        simp only [HalfOpenLatticeBox.translate, Pi.add_apply, Pi.neg_apply]
        ring
      rw [he] at hh
      exact ⟨hh.1, hh.2.1⟩
    have hbound (i : Fin 4) : (B D).upper i - (B D).lower i ≤ ((width + 2 * c.toNat : ℕ) : ℤ) := by
      have hn' := hn i
      have hw := (hwidth i).2
      simp only [compactPacketWorkBox] at hn'
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, hcNat]
      omega
    have hcuts := compactInverseComponent_actual_cuts_card_le_three F x C (B D) g c hc.le
      (fun i => (hwidth i).2) hsmallBudget hn hf' hmiss
    have hpad := compactInverseComponent_actual_endpoint_padding F x C (B D) g (tile D) c (a : ℤ)
      hc.le haZ.le (fun i => (hwidth i).2) hsmallBudget hn hfatD
      (show c + (a : ℤ) ≤ ((c.toNat + a : ℕ) : ℤ) by simp only [Nat.cast_add, hcNat]; rfl) hf
    obtain ⟨T⟩ := exists_actualAtomicStratum_canonical F x (B D)
      (fun i => by have hh := (hphysical i).1; omega)
      (fun i => by
        have hh := hbound i
        have hb : ((width + 2 * c.toNat : ℕ) : ℤ) ≤ (gap : ℤ) := by
          exact_mod_cast (show width + 2 * c.toNat ≤ gap by omega)
        have hgap : (gap : ℤ) ≤ 2 * (F.scale : ℤ) := by
          have hg : gap ≤ 2 * F.scale := by have hh := F.gap_lt_width; omega
          exact_mod_cast hg
        have hs : (0 : ℤ) ≤ F.scale := Nat.cast_nonneg _
        omega)
    have hTile : FiniteRegionTiling P (B D).finsetCells := by
      obtain ⟨tiles, _, hdisj, hcover⟩ := exists_multipleGridTiling (B D) (tile D)
        (fun i => by have hh := (hphysical i).1; omega) (fun i => (hphysical i).2)
      exact ⟨tiles, hdisj, hcover⟩
    refine ⟨?_, hfatD, hcuts, fun i => ⟨(hphysical i).1, hbound i⟩, hpad, hTile, T, ?_⟩
    · simpa only [hcNat] using hn
    · exact T.source_endpoints_padded_of_zero_or_avoidance (a : ℤ) (fun i => (hphysical i).1) hpad

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_actualSignedCompactReplacementFamily_p2mProof_3414d6144a4a := @ContinuousRectangleTilings.exists_actualSignedCompactReplacementFamily_p2mProof_3414d6144a4a
