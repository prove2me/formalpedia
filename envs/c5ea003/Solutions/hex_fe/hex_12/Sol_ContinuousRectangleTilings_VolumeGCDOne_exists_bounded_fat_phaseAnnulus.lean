-- Prove2me | solution 1 for ContinuousRectangleTilings.VolumeGCDOne.exists_bounded_fat_phaseAnnulus
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:52:24.327514+00:00
-- url     : https://prove2.me/submissions/7c27c24b-d4fa-4eed-ab53-4fbfb381de1d

import Mathlib.Data.Finset.Max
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
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Associated
import Definitions.hex_b5.hex_c0.Def_RectangleTilingsExactStretching
import Definitions.hex_79.hex_eb.Def_RectangleTilingsPhaseInversion
import Definitions.hex_26.hex_47.Def_RectangleTilingsPositiveAnnulus
import Definitions.hex_80.hex_00.Def_RectangleTilingsRegionCharge
import Definitions.hex_cb.hex_63.Def_RectangleTilingsMultiplesTiling
import Definitions.hex_bb.hex_b0.Def_RectangleTilingsGeometry
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_52.hex_d3.Def_RectangleTilingsCharges
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_99.hex_66.Def_RectangleTilingsChargeStretching
import Definitions.hex_91.hex_58.Def_RectangleTilingsDirectionalGeometry
import Definitions.hex_48.hex_a2.Def_RectangleTilingsAxisBands
import Theorems.hex_18.hex_47.Thm_ContinuousRectangleTilings_VolumeGCDOne_exists_positive_phaseAnnulus
import Theorems.hex_88.hex_13.Thm_ContinuousRectangleTilings_exists_exact_centered_mesh

/-!
# Exact phase-annulus inversion of fragment charges

The outer phase box has M-divisible half-lengths, so every orthant piece
has an explicit original-tile grid tiling. Its annulus therefore has exactly
the negative of the inner region's complete fragment vector. Positive
annulus tilings also inherit the geometric reduction in the number of cuts.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators











theorem phaseOrthantBox_finsetCells {d : ℕ} (M : ℕ) (negative positive : Fin d → ℕ)
    (σ : Fin d → Bool) :
    (phaseOrthantBox M negative positive σ).finsetCells =
      (phaseOuterBox M negative positive).finsetCells.filter (InCoordinateOrthant σ) := by
  classical
  ext u
  simp only [Finset.mem_filter, HalfOpenLatticeBox.mem_finsetCells_iff]
  constructor
  · intro hu
    constructor
    · intro i
      have h := hu i
      have hn := Int.natCast_nonneg (M * negative i)
      have hp := Int.natCast_nonneg (M * positive i)
      cases hσ : σ i <;> simp only [phaseOrthantBox, phaseOuterBox, hσ, Bool.false_eq_true,
        if_false, if_true] at h ⊢ <;> omega
    · intro i
      have h := hu i
      cases hσ : σ i with
      | false =>
        simp only [phaseOrthantBox, hσ, Bool.false_eq_true, if_false] at h
        simpa only [hσ, Bool.false_eq_true, if_false] using h.2
      | true =>
        simp only [phaseOrthantBox, hσ, if_true] at h
        simpa only [hσ, if_true] using h.1
  · rintro ⟨hu, horth⟩ i
    have h := hu i
    have ho := horth i
    cases hσ : σ i <;> simp only [phaseOrthantBox, phaseOuterBox, hσ,
      Bool.false_eq_true, if_false, if_true] at h ho ⊢ <;> omega

/-- Every orthant portion of a phase box has a positive tiling by any
single palette tile whose sides divide M. -/
theorem exists_phaseOrthantGridTiling {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (negative positive : Fin d → ℕ)
    (σ : Fin d → Bool) :
    ∃ T : Finset (AnchoredBox P), (∀ C ∈ T, C.tile = R) ∧
      (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells ∧
      T.biUnion AnchoredBox.finsetCells = (phaseOrthantBox M negative positive σ).finsetCells := by
  apply exists_multipleGridTiling
  · intro i
    have hn := Int.natCast_nonneg (M * negative i)
    have hp := Int.natCast_nonneg (M * positive i)
    cases hσ : σ i <;> simp only [phaseOrthantBox, hσ, Bool.false_eq_true, if_false, if_true] <;> omega
  · intro i
    have hn : (R.val i : ℤ) ∣ ((M * negative i : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_left (hM i) (negative i)
    have hp : (R.val i : ℤ) ∣ ((M * positive i : ℕ) : ℤ) := by
      exact_mod_cast dvd_mul_of_dvd_left (hM i) (positive i)
    cases hσ : σ i with
    | false => simpa only [phaseOrthantBox, hσ, Bool.false_eq_true, if_false, zero_sub, neg_neg] using hn
    | true => simpa only [phaseOrthantBox, hσ, if_true, sub_zero] using hp

theorem phaseOuterBox_fragmentCharge_eq_zero {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (negative positive : Fin d → ℕ)
    (σ : Fin d → Bool) :
    orthantFragmentCharge P (phaseOuterBox M negative positive).finsetCells σ = 0 := by
  classical
  obtain ⟨T, _, hdisj, hcover⟩ := exists_phaseOrthantGridTiling R M hM negative positive σ
  unfold orthantFragmentCharge
  rw [← phaseOrthantBox_finsetCells, ← hcover]
  exact finiteRegionCharge_tile_union T hdisj



/-- The exact complete incidence-vector inverse furnished by the phase annulus. -/
theorem phase_annulus_fragment_inverse {d : ℕ} {P : Finset (Box d)} (R : ↥P)
    (M : ℕ) (hM : ∀ i, (R.val i : ℕ) ∣ M) (negative positive : Fin d → ℕ)
    (inner : Finset (Site d)) (hinner : inner ⊆ (phaseOuterBox M negative positive).finsetCells) :
    orthantFragmentCharge P ((phaseOuterBox M negative positive).finsetCells \ inner) =
      -orthantFragmentCharge P inner := by
  classical
  funext σ
  have hfilter :
      ((phaseOuterBox M negative positive).finsetCells \ inner).filter (InCoordinateOrthant σ) =
        (phaseOuterBox M negative positive).finsetCells.filter (InCoordinateOrthant σ) \
          inner.filter (InCoordinateOrthant σ) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  have hsub : inner.filter (InCoordinateOrthant σ) ⊆
      (phaseOuterBox M negative positive).finsetCells.filter (InCoordinateOrthant σ) := by
    intro u hu
    exact Finset.mem_filter.mpr ⟨hinner (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  change finiteRegionCharge P (((phaseOuterBox M negative positive).finsetCells \ inner).filter
    (InCoordinateOrthant σ)) = -finiteRegionCharge P (inner.filter (InCoordinateOrthant σ))
  rw [hfilter, finiteRegionCharge_sdiff_of_subset P _ _ hsub]
  have hzero := phaseOuterBox_fragmentCharge_eq_zero R M hM negative positive σ
  change finiteRegionCharge P ((phaseOuterBox M negative positive).finsetCells.filter
    (InCoordinateOrthant σ)) = 0 at hzero
  rw [hzero, zero_sub]

theorem orthantFragmentCharge_biUnion {d : ℕ} {ι : Type*} [DecidableEq ι]
    (P : Finset (Box d)) (T : Finset ι) (cells : ι → Finset (Site d))
    (hdisj : (T : Set ι).PairwiseDisjoint cells) (σ : Fin d → Bool) :
    orthantFragmentCharge P (T.biUnion cells) σ =
      ∑ t ∈ T, orthantFragmentCharge P (cells t) σ := by
  classical
  have hfilter : (T.biUnion cells).filter (InCoordinateOrthant σ) =
      T.biUnion (fun t => (cells t).filter (InCoordinateOrthant σ)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    aesop
  have hfiltered : (T : Set ι).PairwiseDisjoint
      (fun t => (cells t).filter (InCoordinateOrthant σ)) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro u hui huj
    exact Finset.disjoint_left.mp (hdisj hi hj hij)
      (Finset.mem_filter.mp hui).1 (Finset.mem_filter.mp huj).1
  unfold orthantFragmentCharge
  rw [hfilter]
  unfold finiteRegionCharge
  exact Finset.sum_biUnion hfiltered













end ContinuousRectangleTilings

end

/-!
# Exact fat reconstruction on a centered coordinate mesh

Each compressed unit expands by a fixed positive baseline. Put the two
remaining multiples of the period in the units adjacent to the cut.
The exterior collars then expand at the baseline rate.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings







private theorem residue_representative (M : ℕ) (hM : 0 < M) (g h : ℤ) :
    ∃ k, g ≤ k ∧ k < g + (M : ℤ) ∧ Int.ModEq (M : ℤ) k h := by
  have hMi : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  refine ⟨g + (h - g) % (M : ℤ), ?_, ?_, ?_⟩
  · exact le_add_of_nonneg_right (Int.emod_nonneg _ hMi.ne')
  · have he := Int.emod_lt_of_pos (h - g) hMi
    omega
  · apply Int.modEq_iff_dvd.mpr
    refine ⟨(h - g) / (M : ℤ), ?_⟩
    have he := Int.emod_add_mul_ediv (h - g) (M : ℤ)
    omega

/-- Both positive depths reduce to a finite interval of residue
representatives. The resulting mesh recovers the original depths exactly,
has every unit width at least the baseline, and preserves the phase. -/
theorem exists_bounded_representative_mesh (M : ℕ) (hM : 0 < M)
    (a g L R : ℤ) (ha : 0 < a) (hg : 0 < g)
    (hmod : Int.ModEq (M : ℤ) a 1)
    (hL : a * (g + (M : ℤ)) ≤ L) (hR : a * (g + (M : ℤ)) ≤ R) :
    ∃ l r, g ≤ l ∧ l < g + (M : ℤ) ∧ g ≤ r ∧ r < g + (M : ℤ) ∧
      Int.ModEq (M : ℤ) l L ∧ Int.ModEq (M : ℤ) r R ∧
      ∃ φ : ℤ → ℤ, AdmissibleChargeMesh M φ ∧ StrictMono φ ∧
        (∀ t, a ≤ φ (t + 1) - φ t) ∧ φ 0 = 0 ∧ φ (-l) = -L ∧ φ r = R ∧
        (∀ t ≤ -l, φ (-l) - φ t = a * (-l - t)) ∧
        (∀ t ≥ r, φ t - φ r = a * (t - r)) := by
  obtain ⟨l, hlg, hlM, hls⟩ := residue_representative M hM g L
  obtain ⟨r, hrg, hrM, hrs⟩ := residue_representative M hM g R
  refine ⟨l, r, hlg, hlM, hrg, hrM, hls, hrs, ?_⟩
  exact exists_exact_centered_mesh M a l r L R ha hmod (hg.le.trans hlg) (hg.le.trans hrg)
    ((mul_le_mul_of_nonneg_left hlM.le ha.le).trans hL)
    ((mul_le_mul_of_nonneg_left hrM.le ha.le).trans hR) hls hrs (by omega) (by omega)









private theorem tileBounds_finsetCells {d : ℕ} {P : Finset (Box d)} (A : AnchoredBox P) :
    A.latticeBounds.finsetCells = A.finsetCells := by
  ext u
  rw [HalfOpenLatticeBox.mem_finsetCells_iff, AnchoredBox.mem_finsetCells_iff,
    A.latticeBounds_cells]

/-- A finite shell tiling stretches into a disjoint partition with one
expanded carrier for each original tile. -/
theorem stretchedShell_carrier_partition {d : ℕ} {P : Finset (Box d)}
    (φ : Fin d → ℤ → ℤ) (hmono : ∀ i, StrictMono (φ i)) (W C : HalfOpenLatticeBox d)
    (T : Finset (AnchoredBox P))
    (hdisj : (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells)
    (hcover : T.biUnion AnchoredBox.finsetCells = W.finsetCells \ C.finsetCells) :
    let carrier := fun A => stretchedLatticeBox φ A.latticeBounds
    (T : Set (AnchoredBox P)).PairwiseDisjoint (fun A => (carrier A).finsetCells) ∧
      T.biUnion (fun A => (carrier A).finsetCells) =
        (stretchedLatticeBox φ W).finsetCells \ (stretchedLatticeBox φ C).finsetCells := by
  classical
  let cells := fun A : AnchoredBox P => (stretchedLatticeBox φ A.latticeBounds).finsetCells
  have hmem {u v : Site d} (hu : ∀ i, φ i (u i) ≤ v i ∧ v i < φ i (u i + 1))
      (A : AnchoredBox P) : v ∈ cells A ↔ u ∈ A.finsetCells := by
    change v ∈ (stretchedLatticeBox φ A.latticeBounds).finsetCells ↔ _
    rw [mem_stretched_iff_mem_mesh_cell φ hmono _ u v hu, tileBounds_finsetCells]
  change (T : Set (AnchoredBox P)).PairwiseDisjoint cells ∧ T.biUnion cells = _
  constructor
  · intro A hA B hB hne
    apply Finset.disjoint_left.mpr
    intro v hvA hvB
    obtain ⟨u, hu⟩ := exists_mesh_cell φ hmono A.latticeBounds hvA
    exact Finset.disjoint_left.mp (hdisj hA hB hne) ((hmem hu A).mp hvA) ((hmem hu B).mp hvB)
  · ext v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨A, hA, hvA⟩
      obtain ⟨u, hu⟩ := exists_mesh_cell φ hmono A.latticeBounds hvA
      have h := Finset.mem_biUnion.mpr ⟨A, hA, (hmem hu A).mp hvA⟩
      rw [hcover, Finset.mem_sdiff] at h
      exact ⟨(mem_stretched_iff_mem_mesh_cell φ hmono W u v hu).mpr h.1,
        fun hC => h.2 ((mem_stretched_iff_mem_mesh_cell φ hmono C u v hu).mp hC)⟩
    · rintro ⟨hvW, hvC⟩
      obtain ⟨u, hu⟩ := exists_mesh_cell φ hmono W hvW
      have h : u ∈ W.finsetCells \ C.finsetCells :=
        Finset.mem_sdiff.mpr ⟨(mem_stretched_iff_mem_mesh_cell φ hmono W u v hu).mp hvW,
          fun hC => hvC ((mem_stretched_iff_mem_mesh_cell φ hmono C u v hu).mpr hC)⟩
      rw [← hcover] at h
      obtain ⟨A, hA, huA⟩ := Finset.mem_biUnion.mp h
      exact ⟨A, hA, (hmem hu A).mpr huA⟩



end ContinuousRectangleTilings

/-!
# Bounded positive inverse at a full junction

A finite original-tile annulus around the compressed carrier stretches to
a bounded number of fat carriers. Each carrier still tiles by its original
type, and the enlarged outer phase box has zero charge in each orthant.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

open scoped BigOperators

private theorem tileCount_le_region {d : ℕ} {P : Finset (Box d)} (T : Finset (AnchoredBox P))
    (U : Finset (Site d)) (hdisj : (T : Set (AnchoredBox P)).PairwiseDisjoint AnchoredBox.finsetCells)
    (hsub : ∀ A ∈ T, A.finsetCells ⊆ U) : T.card ≤ U.card := by
  have hmem (A : AnchoredBox P) : A.anchor ∈ A.finsetCells := by
    apply (A.mem_finsetCells_iff _).mpr
    apply (A.mem_cells_iff_bounds _).mpr
    intro i
    have hp : (0 : ℤ) < (A.tile.val i : ℕ) := by exact_mod_cast (A.tile.val i).property
    exact ⟨le_rfl, lt_add_of_pos_right _ hp⟩
  refine Finset.card_le_card_of_injOn AnchoredBox.anchor (fun A hA => hsub A hA (hmem A)) ?_
  intro A hA B hB hab
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj hA hB hne) (hmem A) (hab.symm ▸ hmem B)

private theorem nonnegative_multiple_as_nat {M : ℕ} (hM : 0 < M) (b : ℤ)
    (hb : 0 ≤ b) (hm : (M : ℤ) ∣ b) : ∃ n : ℕ, b = ((M * n : ℕ) : ℤ) := by
  obtain ⟨k, hk⟩ := hm
  have hMi : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hk0 : 0 ≤ k := by
    apply nonneg_of_mul_nonneg_left _ hMi
    rwa [mul_comm, ← hk]
  exact ⟨k.toNat, by rw [Nat.cast_mul, Int.toNat_of_nonneg hk0, hk]⟩

private theorem stretched_phaseOuterBox {d : ℕ} {M : ℕ}
    (hM : 0 < M) (negative positive : Fin d → ℕ) (φ : Fin d → ℤ → ℤ)
    (hφ : ∀ i, AdmissibleChargeMesh M (φ i)) (hφ0 : ∀ i, φ i 0 = 0)
    (hmono : ∀ i, StrictMono (φ i)) :
    ∃ n p : Fin d → ℕ,
      stretchedLatticeBox φ (phaseOuterBox M negative positive) = phaseOuterBox M n p := by
  classical
  have hm (i : Fin d) (x : ℤ) (hx : (M : ℤ) ∣ x) : (M : ℤ) ∣ φ i x := by
    have h := (hφ i).dvd_interval (M : ℤ) 0 x (dvd_refl _)
    simpa only [hφ0 i, sub_zero] using h (by simpa only [sub_zero] using hx)
  let W := phaseOuterBox M negative positive
  have hlo (i : Fin d) : ∃ n : ℕ, -(φ i (W.lower i)) = ((M * n : ℕ) : ℤ) := by
    apply nonnegative_multiple_as_nat hM
    · have h := (hmono i).monotone (show W.lower i ≤ 0 by
        change -(↑(M * negative i) : ℤ) ≤ 0
        omega)
      rwa [hφ0 i, ← neg_nonneg] at h
    · apply dvd_neg.mpr
      apply hm
      change (M : ℤ) ∣ -(↑(M * negative i) : ℤ)
      simp
  have hhi (i : Fin d) : ∃ n : ℕ, φ i (W.upper i) = ((M * n : ℕ) : ℤ) := by
    apply nonnegative_multiple_as_nat hM
    · have h := (hmono i).monotone (show 0 ≤ W.upper i from Int.natCast_nonneg _)
      rwa [hφ0 i] at h
    · apply hm
      change (M : ℤ) ∣ (↑(M * positive i) : ℤ)
      simp
  choose n hn using hlo
  choose p hp using hhi
  refine ⟨n, p, HalfOpenLatticeBox.ext ?_ ?_⟩
  · funext i
    change φ i (W.lower i) = -(↑(M * n i) : ℤ)
    have h := hn i
    omega
  · exact funext hp

/-- A sufficiently fat carrier crossing all coordinate cuts has a positive
orthant-charge inverse with uniformly bounded carrier count. The carriers
are original-grid rectangles and every one misses at least one cut. -/
theorem VolumeGCDOne.exists_bounded_fat_phaseAnnulus_p2mProof_33b874ef51bb {d : ℕ} {P : Finset (Box d)}
    (hV : VolumeGCDOne P) (M : ℕ) (hM : 0 < M)
    (hMtile : ∀ R ∈ P, ∀ i, (R i : ℕ) ∣ M)
    (a : ℤ) (ha : 0 < a) (haM : Int.ModEq (M : ℤ) a 1) :
    ∃ (bound : ℕ) (collar : ℤ), ∀ (C : HalfOpenLatticeBox d) (R : ↥P),
      (∀ i, a * (1 + (M : ℤ)) ≤ -C.lower i ∧ a * (1 + (M : ℤ)) ≤ C.upper i) →
      (∀ i, (R.val i : ℤ) ∣ C.upper i - C.lower i) →
      ∃ (W : HalfOpenLatticeBox d) (T : Finset (AnchoredBox P)) (B : AnchoredBox P → HalfOpenLatticeBox d),
        C.IsNestedIn W ∧ (∀ i, C.lower i - W.lower i < collar ∧ W.upper i - C.upper i < collar) ∧
        T.card ≤ bound ∧
        (T : Set (AnchoredBox P)).PairwiseDisjoint (fun A => (B A).finsetCells) ∧
        T.biUnion (fun A => (B A).finsetCells) = W.finsetCells \ C.finsetCells ∧
        (∀ A ∈ T, (∀ i, a ≤ (B A).upper i - (B A).lower i ∧
          ((A.tile.val i : ℤ) ∣ (B A).upper i - (B A).lower i) ∧
          ((B A).lower i ≠ 0 → a ≤ |(B A).lower i|) ∧
          ((B A).upper i ≠ 0 → a ≤ |(B A).upper i|)) ∧
          ¬ ∀ i, (B A).lower i ≤ 0 ∧ 0 < (B A).upper i) ∧
        (∀ σ, (∑ A ∈ T, orthantFragmentCharge P (B A).finsetCells σ) =
          -orthantFragmentCharge P C.finsetCells σ) := by
  classical
  obtain ⟨cutoff, hannulus⟩ := hV.exists_positive_phaseAnnulus M hM
    (fun R => hMtile R.val R.property)
  let cap := cutoff + 4 * M + 4
  let collar := a * ((cutoff : ℤ) + 2 * (M : ℤ))
  refine ⟨(latticeCube d cap).card, collar, fun C R hfat hdiv => ?_⟩
  have hone : (0 : ℤ) < 1 + (M : ℤ) := by positivity
  have ht : 0 < a * (1 + (M : ℤ)) := mul_pos ha hone
  have hcenter (i : Fin d) : C.lower i < 0 ∧ 0 < C.upper i := by
    obtain ⟨hlo, hhi⟩ := hfat i
    omega
  have hmesh (i : Fin d) := exists_bounded_representative_mesh M hM a 1 (-C.lower i) (C.upper i)
    ha (by norm_num) haM (hfat i).1 (hfat i).2
  choose l r hl hlM hr hrM hlres hrres hφ using hmesh
  choose φ hmod hmono hw hφ0 hφl hφr hφleft hφright using hφ
  let C₀ : HalfOpenLatticeBox d := ⟨fun i => -l i, r⟩
  have hCd (i : Fin d) : (R.val i : ℤ) ∣ C₀.upper i - C₀.lower i := by
    have hc : Int.ModEq (M : ℤ) (r i + l i) (C.upper i + -C.lower i) :=
      (hrres i).add (hlres i)
    have hMi : (R.val i : ℤ) ∣ (M : ℤ) := by exact_mod_cast hMtile _ R.property i
    have hd := hMi.trans hc.dvd
    convert dvd_sub (hdiv i) hd using 1
    change (r i - -l i) = (C.upper i - C.lower i) - (C.upper i + -C.lower i - (r i + l i))
    ring
  have hCC : stretchedLatticeBox φ C₀ = C :=
    HalfOpenLatticeBox.ext (funext fun i => by simpa [stretchedLatticeBox, C₀] using hφl i)
      (funext hφr)
  obtain ⟨A, negative, positive, _, hCA, hAW, _, _, hcollar, htile, _⟩ :=
    hannulus C₀ R (fun i => ⟨by change -l i ≤ 0; have := hl i; omega,
                              by change 0 ≤ r i; have := hr i; omega⟩) hCd
  let W₀ := phaseOuterBox M negative positive
  let W := stretchedLatticeBox φ W₀
  let B (A : AnchoredBox P) := stretchedLatticeBox φ A.latticeBounds
  obtain ⟨T, hdisj, hcover⟩ := htile
  have hnested : C.IsNestedIn W := by
    rw [← hCC]
    intro i
    exact ⟨(hmono i).monotone ((hAW i).1.trans (hCA i).1), (hmono i).monotone (hCA i).2.1,
      (hmono i).monotone ((hCA i).2.2.trans (hAW i).2.2)⟩
  have hcollar' (i : Fin d) : C.lower i - W.lower i < collar ∧ W.upper i - C.upper i < collar := by
    have hlo : W₀.lower i ≤ -l i := (hAW i).1.trans (hCA i).1
    have hhi : r i ≤ W₀.upper i := (hCA i).2.2.trans (hAW i).2.2
    change C.lower i - φ i (W₀.lower i) < collar ∧ φ i (W₀.upper i) - C.upper i < collar
    have he : φ i (-l i) = C.lower i := by simpa using hφl i
    rw [← he, ← hφr i, hφleft i _ hlo, hφright i _ hhi]
    have hle : (cutoff : ℤ) + (M : ℤ) ≤ (cutoff : ℤ) + 2 * (M : ℤ) := by
      have hn := Int.natCast_nonneg M
      omega
    exact ⟨mul_lt_mul_of_pos_left ((hcollar i).1.trans_le hle) ha,
      mul_lt_mul_of_pos_left (hcollar i).2 ha⟩
  have hsub (D : AnchoredBox P) (hD : D ∈ T) : D.finsetCells ⊆ W₀.finsetCells := by
    intro u hu
    have hm := Finset.mem_biUnion.mpr ⟨D, hD, hu⟩
    rw [hcover, Finset.mem_sdiff] at hm
    exact hm.1
  have hcube : W₀.finsetCells ⊆ latticeCube d cap := by
    intro u hu
    apply (mem_latticeCube u).mpr
    intro i
    have hi := (W₀.mem_finsetCells_iff u).mp hu i
    have hbd := hcollar i
    have hlo := hlM i
    have hhi := hrM i
    change -l i - W₀.lower i < (cutoff : ℤ) + (M : ℤ) ∧
      W₀.upper i - r i < (cutoff : ℤ) + 2 * (M : ℤ) at hbd
    change W₀.lower i ≤ u i ∧ u i < W₀.upper i at hi
    rw [abs_le]
    dsimp [cap]
    constructor <;> omega
  obtain ⟨hdisj', hcover'⟩ := stretchedShell_carrier_partition φ hmono W₀ C₀ T hdisj hcover
  rw [hCC] at hcover'
  change T.biUnion (fun D => (B D).finsetCells) = W.finsetCells \ C.finsetCells at hcover'
  refine ⟨W, T, B, hnested, hcollar',
    (tileCount_le_region T _ hdisj hsub).trans (Finset.card_le_card hcube),
    hdisj', hcover', ?_, ?_⟩
  · intro D hD
    constructor
    · intro i
      have hAbs (t : ℤ) (ht : φ i t ≠ 0) : a ≤ |φ i t| := by
        by_cases hn : t < 0
        · have hneg := (hmono i) hn
          rw [hφ0 i] at hneg
          rw [abs_of_neg hneg]
          have hs := hw i (-1)
          rw [show (-1 : ℤ) + 1 = 0 by norm_num, hφ0 i] at hs
          have hle := (hmono i).monotone (show t ≤ -1 by omega)
          omega
        · have hpos : 0 < t := by
            by_contra! h
            have he : t = 0 := by omega
            apply ht
            rw [he, hφ0 i]
          have hpos' := (hmono i) hpos
          rw [hφ0 i] at hpos'
          rw [abs_of_pos hpos']
          have hs := hw i 0
          rw [zero_add, hφ0 i] at hs
          have hle := (hmono i).monotone (show 1 ≤ t by omega)
          omega
      have hstep : D.latticeBounds.lower i + 1 ≤ D.latticeBounds.upper i := by
        change D.anchor i + 1 ≤ D.anchor i + (D.tile.val i : ℤ)
        have hp : (0 : ℤ) < (D.tile.val i : ℤ) := by exact_mod_cast (D.tile.val i).property
        omega
      refine ⟨?_, ?_, hAbs _, hAbs _⟩
      · have he := (hmono i).monotone hstep
        have hu := hw i (D.latticeBounds.lower i)
        change a ≤ φ i (D.latticeBounds.upper i) - φ i (D.latticeBounds.lower i)
        omega
      · apply (hmod i).dvd_interval (D.tile.val i : ℤ) (D.latticeBounds.lower i)
          (D.latticeBounds.upper i)
        · exact_mod_cast hMtile _ D.tile.property i
        · change (D.tile.val i : ℤ) ∣ D.anchor i + (D.tile.val i : ℤ) - D.anchor i
          simp
    · intro hAll
      have hzero : (0 : Site d) ∈ (B D).finsetCells := by
        apply ((B D).mem_finsetCells_iff _).mpr
        exact hAll
      have hu : (0 : Site d) ∈ T.biUnion (fun D => (B D).finsetCells) :=
        Finset.mem_biUnion.mpr ⟨D, hD, hzero⟩
      rw [hcover', Finset.mem_sdiff] at hu
      exact hu.2 ((C.mem_finsetCells_iff _).mpr
        (fun i => ⟨(hcenter i).1.le, (hcenter i).2⟩))
  · intro σ
    rw [← orthantFragmentCharge_biUnion P T (fun D => (B D).finsetCells) hdisj' σ, hcover']
    obtain ⟨n, p, hW⟩ := stretched_phaseOuterBox hM negative positive φ hmod hφ0 hmono
    change W = phaseOuterBox M n p at hW
    rw [hW]
    have hCW := hnested.finsetCells_subset
    rw [hW] at hCW
    exact congrFun (phase_annulus_fragment_inverse R M (hMtile R.val R.property) n p C.finsetCells hCW) σ

end ContinuousRectangleTilings

theorem solution : type_of% @ContinuousRectangleTilings.VolumeGCDOne.exists_bounded_fat_phaseAnnulus_p2mProof_33b874ef51bb := @ContinuousRectangleTilings.VolumeGCDOne.exists_bounded_fat_phaseAnnulus_p2mProof_33b874ef51bb
