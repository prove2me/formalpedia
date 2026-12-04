-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_regulatedFaceFamily
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:37:49.791937+00:00
-- url     : https://prove2.me/submissions/3ee28fce-82ea-427c-ab9f-f53a81400a52

import Mathlib.Topology.Piecewise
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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Definitions.hex_6e.hex_7a.Def_RectangleTilingsMarkerColoring
import Definitions.hex_8e.hex_5d.Def_RectangleTilingsColoredMarkers
import Definitions.hex_ae.hex_33.Def_RectangleTilingsMarkers
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_f9.hex_67.Def_RectangleTilingsRegulatedMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_17.hex_76.Def_RectangleTilingsRegulatedCover
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_45.hex_7c.Def_RectangleTilingsFaceLevels
import Definitions.hex_85.hex_af.Def_RectangleTilingsAdjustedCover

/-!
# Clopen markers for finite sets of lattice shifts

Local finite-coordinate separation gives a countable clopen independent cover.
A greedy construction then gives a clopen independent set whose finite shift
saturation covers the whole free binary shift.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open Set Topology TopologicalSpace









theorem continuous_marker_shiftFree {d : ℕ} (g : Site d) :
    Continuous (shiftFree g : FreeBinaryShift d → FreeBinaryShift d) := by
  exact (continuous_pi (fun u => (continuous_apply (u - g)).comp continuous_subtype_val)).subtype_mk
    (fun x => (shiftFree g x).property)



/-- A finite set of nontrivial shifts can be separated by one clopen cylinder
neighborhood of any free configuration. -/
theorem exists_clopen_shift_independent_neighborhood {d : ℕ} (F : Finset (Site d))
    (x : FreeBinaryShift d) :
    ∃ U : Set (FreeBinaryShift d), IsClopen U ∧ x ∈ U ∧ ShiftIndependent F U := by
  classical
  let G := ↥(F.erase 0)
  have hsep (g : G) : ∃ u : Site d, x.val (u - g.val) ≠ x.val u := by
    have hne : shift g.val x.val ≠ x.val := by
      intro heq
      exact (Finset.mem_erase.mp g.property).1 (x.property g.val heq)
    exact Function.ne_iff.mp hne
  choose u hu using hsep
  let C (g : G) : Set (FreeBinaryShift d) :=
    {y | y.val (u g) = x.val (u g) ∧ y.val (u g - g.val) = x.val (u g - g.val)}
  have hC (g : G) : IsClopen (C g) := by
    have heval (v : Site d) : Continuous (fun y : FreeBinaryShift d => y.val v) :=
      (continuous_apply v).comp continuous_subtype_val
    exact ((isClopen_discrete {x.val (u g)}).preimage (heval (u g))).inter
      ((isClopen_discrete {x.val (u g - g.val)}).preimage (heval (u g - g.val)))
  refine ⟨⋂ g : G, C g, isClopen_iInter_of_finite hC, ?_, ?_⟩
  · exact mem_iInter.mpr (fun _ => ⟨rfl, rfl⟩)
  · intro g hg hgne y hy hshift
    let a : G := ⟨g, Finset.mem_erase.mpr ⟨hgne, hg⟩⟩
    have hy' := mem_iInter.mp hy a
    have hshift' := mem_iInter.mp hshift a
    have hleft : y.val (u a - g) = x.val (u a) := hshift'.1
    exact hu a (hy'.2.symm.trans hleft)

/-- Second countability turns the local independent neighborhoods into a
countable clopen cover, allowing empty entries in the enumeration. -/
theorem exists_countable_clopen_independent_cover {d : ℕ} (F : Finset (Site d)) :
    ∃ C : ℕ → Set (FreeBinaryShift d),
      (∀ n, IsClopen (C n)) ∧ (∀ n, ShiftIndependent F (C n)) ∧
      ∀ x : FreeBinaryShift d, ∃ n, x ∈ C n := by
  classical
  choose U hU hx hI using exists_clopen_shift_independent_neighborhood F
  obtain ⟨T, hTcount, hT⟩ := isOpen_iUnion_countable U (fun x => (hU x).isOpen)
  letI : Countable T := hTcount.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat (Option T)
  let C : ℕ → Set (FreeBinaryShift d) := fun n =>
    match e n with
    | none => ∅
    | some t => U t.val
  refine ⟨C, ?_, ?_, ?_⟩
  · intro n
    cases hn : e n with
    | none => simpa only [C, hn] using
        (isClopen_empty : IsClopen (∅ : Set (FreeBinaryShift d)))
    | some t => simpa only [C, hn] using hU t.val
  · intro n
    cases hn : e n with
    | none =>
      have heq : C n = ∅ := by simp only [C, hn]
      rw [heq]
      intro g _ _ x hx
      exact False.elim hx
    | some t => simpa only [C, hn] using hI t.val
  · intro x
    have hxU : x ∈ ⋃ y, U y := mem_iUnion.mpr ⟨x, hx x⟩
    rw [← hT] at hxU
    obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.mp hxU
    obtain ⟨n, hn⟩ := he (some (⟨t, ht⟩ : T))
    exact ⟨n, by simpa only [C, hn] using hxt⟩



theorem isClopen_markerSaturation {d : ℕ} (F : Finset (Site d))
    {S : Set (FreeBinaryShift d)} (hS : IsClopen S) : IsClopen (markerSaturation F S) :=
  isClopen_biUnion_finset (fun g _ => hS.preimage (continuous_marker_shiftFree g))



theorem markerStage_monotone {d : ℕ} (F : Finset (Site d))
    (C : ℕ → Set (FreeBinaryShift d)) : Monotone (markerStage F C) := by
  apply monotone_nat_of_le_succ
  intro n
  exact subset_union_left

theorem isClopen_markerStage {d : ℕ} (F : Finset (Site d))
    (C : ℕ → Set (FreeBinaryShift d)) (hC : ∀ n, IsClopen (C n)) :
    ∀ n, IsClopen (markerStage F C n) := by
  intro n
  induction n with
  | zero => exact isClopen_empty
  | succ n ih => exact ih.union ((hC n).diff (isClopen_markerSaturation F ih))

theorem independent_markerStage {d : ℕ} (F : Finset (Site d))
    (hFsymm : ∀ g ∈ F, -g ∈ F) (C : ℕ → Set (FreeBinaryShift d))
    (hC : ∀ n, ShiftIndependent F (C n)) : ∀ n, ShiftIndependent F (markerStage F C n) := by
  intro n
  induction n with
  | zero =>
    intro g _ _ x hx
    exact False.elim hx
  | succ n ih =>
    intro g hg hgne x hx hy
    change x ∈ markerStage F C n ∪ (C n \ markerSaturation F (markerStage F C n)) at hx
    change shiftFree g x ∈ markerStage F C n ∪
      (C n \ markerSaturation F (markerStage F C n)) at hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact ih g hg hgne x hx hy
    · apply hy.2
      refine mem_iUnion.mpr ⟨-g, mem_iUnion.mpr ⟨hFsymm g hg, ?_⟩⟩
      change shiftFree (-g) (shiftFree g x) ∈ markerStage F C n
      simpa only [marker_shiftFree_neg_cancel] using hx
    · exact hx.2 (mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨hg, hy⟩⟩)
    · exact hC n g hg hgne x hx.1 hy.1



theorem isOpen_markerSet {d : ℕ} (F : Finset (Site d))
    (C : ℕ → Set (FreeBinaryShift d)) (hC : ∀ n, IsClopen (C n)) :
    IsOpen (markerSet F C) :=
  isOpen_iUnion (fun n => (isClopen_markerStage F C hC n).isOpen)

theorem independent_markerSet {d : ℕ} (F : Finset (Site d))
    (hFsymm : ∀ g ∈ F, -g ∈ F) (C : ℕ → Set (FreeBinaryShift d))
    (hC : ∀ n, ShiftIndependent F (C n)) : ShiftIndependent F (markerSet F C) := by
  intro g hg hgne x hx hy
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  obtain ⟨m, hm⟩ := mem_iUnion.mp hy
  exact independent_markerStage F hFsymm C hC (max n m) g hg hgne x
    (markerStage_monotone F C (le_max_left n m) hn)
    (markerStage_monotone F C (le_max_right n m) hm)

theorem markerSet_saturates {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (C : ℕ → Set (FreeBinaryShift d)) (hcover : ∀ x, ∃ n, x ∈ C n) :
    ∀ x : FreeBinaryShift d, ∃ g ∈ F, shiftFree g x ∈ markerSet F C := by
  intro x
  obtain ⟨n, hn⟩ := hcover x
  by_cases hx : x ∈ markerSaturation F (markerStage F C n)
  · obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hx
    exact ⟨g, hg, mem_iUnion.mpr ⟨n, hxg⟩⟩
  · have hnew : x ∈ markerStage F C (n + 1) := Or.inr ⟨hn, hx⟩
    refine ⟨0, hFzero, ?_⟩
    simpa only [marker_shiftFree_zero] using
      (mem_iUnion.mpr ⟨n + 1, hnew⟩ : x ∈ markerSet F C)

/-- Maximality makes the complement of the open independent union open as
well: every nonmarker has a nonzero `F`-neighbor in the marker set. -/
theorem isClopen_markerSet {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (hFsymm : ∀ g ∈ F, -g ∈ F) (C : ℕ → Set (FreeBinaryShift d))
    (hCclopen : ∀ n, IsClopen (C n)) (hCind : ∀ n, ShiftIndependent F (C n))
    (hcover : ∀ x, ∃ n, x ∈ C n) : IsClopen (markerSet F C) := by
  classical
  have hopen := isOpen_markerSet F C hCclopen
  have hind := independent_markerSet F hFsymm C hCind
  have hcomp : (markerSet F C)ᶜ = ⋃ g ∈ F.erase 0, shiftFree g ⁻¹' markerSet F C := by
    ext x
    constructor
    · intro hx
      obtain ⟨g, hg, hxg⟩ := markerSet_saturates F hFzero C hcover x
      have hgne : g ≠ 0 := by
        rintro rfl
        exact hx (by simpa only [marker_shiftFree_zero] using hxg)
      exact mem_iUnion₂.mpr ⟨g, Finset.mem_erase.mpr ⟨hgne, hg⟩, hxg⟩
    · intro hx hxM
      obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hx
      exact hind g (Finset.mem_erase.mp hg).2 (Finset.mem_erase.mp hg).1 x hxM hxg
  have hcompopen : IsOpen (markerSet F C)ᶜ := by
    rw [hcomp]
    exact isOpen_biUnion (fun g _ => hopen.preimage (continuous_marker_shiftFree g))
  exact ⟨isOpen_compl_iff.mp hcompopen, hopen⟩

/-- A clopen marker is independent under the nonzero shifts in a finite
symmetric set, and every configuration is within an `F`-shift of a marker. -/
theorem exists_clopen_marker {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (hFsymm : ∀ g ∈ F, -g ∈ F) :
    ∃ M : Set (FreeBinaryShift d), IsClopen M ∧ ShiftIndependent F M ∧
      ∀ x : FreeBinaryShift d, ∃ g ∈ F, shiftFree g x ∈ M := by
  obtain ⟨C, hCclopen, hCind, hcover⟩ := exists_countable_clopen_independent_cover F
  exact ⟨markerSet F C,
    isClopen_markerSet F hFzero hFsymm C hCclopen hCind hcover,
    independent_markerSet F hFsymm C hCind,
    markerSet_saturates F hFzero C hcover⟩

end ContinuousRectangleTilings

end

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













theorem markerPositions_separated {d R : ℕ} {M : Set (FreeBinaryShift d)}
    (hM : ShiftIndependent (latticeCube d R) M) (x : FreeBinaryShift d) :
    LatticeSeparated R (markerPositions M x) := by
  intro a ha b hb hab hclose
  have hg : a - b ∈ latticeCube d R := (coordinateDistLE_iff_sub_mem_cube a b).mp hclose
  apply hM (a - b) hg (sub_ne_zero.mpr hab) (shiftFree (-a) x) ha
  have heq : (a - b) + -a = -b := by abel
  rw [marker_shiftFree_add, heq]
  exact hb

theorem markerPositions_syndetic {d R : ℕ} {M : Set (FreeBinaryShift d)}
    (hM : ∀ x : FreeBinaryShift d, ∃ g ∈ latticeCube d R, shiftFree g x ∈ M)
    (x : FreeBinaryShift d) : LatticeSyndetic R (markerPositions M x) := by
  intro a
  obtain ⟨g, hg, hmark⟩ := hM (shiftFree (-a) x)
  refine ⟨a - g, ?_, ?_⟩
  · change shiftFree (-(a - g)) x ∈ M
    have heq : g + -a = -(a - g) := by abel
    simpa only [marker_shiftFree_add, heq] using hmark
  · apply (coordinateDistLE_iff_sub_mem_cube (a - g) a).mpr
    have heq : (a - g) - a = -g := by abel
    rw [heq]
    exact neg_mem_latticeCube hg

/-- A clopen marker whose orbitwise sites are separated by more than `R` in
sup-distance and are within distance `R` of every lattice site. -/
theorem exists_clopen_lattice_marker (d R : ℕ) :
    ∃ M : Set (FreeBinaryShift d), IsClopen M ∧
      ∀ x : FreeBinaryShift d,
        LatticeSeparated R (markerPositions M x) ∧ LatticeSyndetic R (markerPositions M x) := by
  obtain ⟨M, hclopen, hind, hcover⟩ := exists_clopen_marker (latticeCube d R)
    (zero_mem_latticeCube d R) (fun _ hg => neg_mem_latticeCube hg)
  exact ⟨M, hclopen, fun x => ⟨markerPositions_separated hind x, markerPositions_syndetic hcover x⟩⟩





theorem markerConfiguration_true_set {d : ℕ} (M : Set (FreeBinaryShift d))
    (x : FreeBinaryShift d) :
    {u | markerConfiguration M x u = true} = markerPositions M x := by
  ext u
  exact markerConfiguration_eq_true M x u

theorem continuous_markerConfiguration {d : ℕ} {M : Set (FreeBinaryShift d)}
    (hM : IsClopen M) : Continuous (markerConfiguration M) := by
  apply continuous_pi
  intro u
  exact (continuous_boolIndicator_iff_isClopen M).mpr hM |>.comp (continuous_marker_shiftFree (-u))

theorem markerConfiguration_equivariant {d : ℕ} (M : Set (FreeBinaryShift d))
    (g : Site d) (x : FreeBinaryShift d) :
    markerConfiguration M (shiftFree g x) = shift g (markerConfiguration M x) := by
  funext u
  have heq : -u + g = -(u - g) := by abel
  simp only [markerConfiguration, shift, marker_shiftFree_add, heq]



end ContinuousRectangleTilings

end

/-!
# Finite continuous coloring of marker graphs

The graph is given by finitely many lattice shifts on a clopen vertex set.
A clopen maximal independent set lowers the remaining degree by one, yielding
a continuous coloring with one more color than the specified degree bound.
The degree bound is explicit so that geometric packing bounds may be supplied
without replacing them by the generally larger number of available shifts.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open Set TopologicalSpace Topology

theorem markerSet_subset_of_coverSubset {d : ℕ} (F : Finset (Site d))
    (C : ℕ → Set (FreeBinaryShift d)) {A : Set (FreeBinaryShift d)}
    (hC : ∀ n, C n ⊆ A) : markerSet F C ⊆ A := by
  have hstage : ∀ n, markerStage F C n ⊆ A := by
    intro n
    induction n with
    | zero => exact empty_subset A
    | succ n ih =>
      intro x hx
      rcases hx with hx | hx
      · exact ih hx
      · exact hC n hx.1
  intro x hx
  obtain ⟨n, hn⟩ := mem_iUnion.mp hx
  exact hstage n hn

theorem markerSet_saturates_on {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (C : ℕ → Set (FreeBinaryShift d)) {A : Set (FreeBinaryShift d)}
    (hcover : ∀ x ∈ A, ∃ n, x ∈ C n) :
    ∀ x ∈ A, ∃ g ∈ F, shiftFree g x ∈ markerSet F C := by
  intro x hxA
  obtain ⟨n, hn⟩ := hcover x hxA
  by_cases hx : x ∈ markerSaturation F (markerStage F C n)
  · obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hx
    exact ⟨g, hg, mem_iUnion.mpr ⟨n, hxg⟩⟩
  · have hnew : x ∈ markerStage F C (n + 1) := Or.inr ⟨hn, hx⟩
    refine ⟨0, hFzero, ?_⟩
    simpa only [marker_shiftFree_zero] using
      (mem_iUnion.mpr ⟨n + 1, hnew⟩ : x ∈ markerSet F C)

/-- A clopen vertex set has a clopen maximal independent subset for a finite
symmetric family of free lattice shifts. -/
theorem exists_relative_clopen_marker {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (hFsymm : ∀ g ∈ F, -g ∈ F) (A : Set (FreeBinaryShift d)) (hA : IsClopen A) :
    ∃ M : Set (FreeBinaryShift d), IsClopen M ∧ M ⊆ A ∧ ShiftIndependent F M ∧
      ∀ x ∈ A, ∃ g ∈ F, shiftFree g x ∈ M := by
  classical
  obtain ⟨C, hCclopen, hCind, hCcover⟩ := exists_countable_clopen_independent_cover F
  let D : ℕ → Set (FreeBinaryShift d) := fun n => C n ∩ A
  have hDclopen (n : ℕ) : IsClopen (D n) := (hCclopen n).inter hA
  have hDind (n : ℕ) : ShiftIndependent F (D n) := by
    intro g hg hgne x hx hshift
    exact hCind n g hg hgne x hx.1 hshift.1
  have hDcover : ∀ x ∈ A, ∃ n, x ∈ D n := by
    intro x hxA
    obtain ⟨n, hn⟩ := hCcover x
    exact ⟨n, hn, hxA⟩
  let M := markerSet F D
  have hMopen : IsOpen M := isOpen_markerSet F D hDclopen
  have hMsub : M ⊆ A := markerSet_subset_of_coverSubset F D (fun _ _ hx => hx.2)
  have hMind : ShiftIndependent F M := independent_markerSet F hFsymm D hDind
  have hMcover : ∀ x ∈ A, ∃ g ∈ F, shiftFree g x ∈ M :=
    markerSet_saturates_on F hFzero D hDcover
  have hcomp : Mᶜ = Aᶜ ∪ ⋃ g ∈ F.erase 0, shiftFree g ⁻¹' M := by
    ext x
    constructor
    · intro hxM
      by_cases hxA : x ∈ A
      · obtain ⟨g, hg, hxg⟩ := hMcover x hxA
        have hgne : g ≠ 0 := by
          rintro rfl
          exact hxM (by simpa only [marker_shiftFree_zero] using hxg)
        exact Or.inr (mem_iUnion₂.mpr ⟨g, Finset.mem_erase.mpr ⟨hgne, hg⟩, hxg⟩)
      · exact Or.inl hxA
    · intro hx hxM
      rcases hx with hxA | hx
      · exact hxA (hMsub hxM)
      · obtain ⟨g, hg, hxg⟩ := mem_iUnion₂.mp hx
        exact hMind g (Finset.mem_erase.mp hg).2 (Finset.mem_erase.mp hg).1 x hxM hxg
  have hMcompopen : IsOpen Mᶜ := by
    rw [hcomp]
    exact hA.compl.isOpen.union
      (isOpen_biUnion (fun g _ => hMopen.preimage (continuous_marker_shiftFree g)))
  exact ⟨M, ⟨isOpen_compl_iff.mp hMcompopen, hMopen⟩, hMsub, hMind, hMcover⟩









theorem markerDegreeBound_diff {d K : ℕ} {F : Finset (Site d)}
    {A M : Set (FreeBinaryShift d)} (hMsub : M ⊆ A)
    (hMcover : ∀ x ∈ A, ∃ g ∈ F, shiftFree g x ∈ M)
    (hdegree : MarkerDegreeBound F A (K + 1)) : MarkerDegreeBound F (A \ M) K := by
  classical
  intro x hx
  obtain ⟨g, hg, hxg⟩ := hMcover x hx.1
  have hgne : g ≠ 0 := by
    rintro rfl
    exact hx.2 (by simpa only [marker_shiftFree_zero] using hxg)
  have hgA : g ∈ markerNeighbors F A x :=
    (mem_markerNeighbors F A x g).mpr ⟨hg, hgne, hMsub hxg⟩
  have hgnot : g ∉ markerNeighbors F (A \ M) x := by
    intro h
    exact ((mem_markerNeighbors F (A \ M) x g).mp h).2.2.2 hxg
  have hsubset : markerNeighbors F (A \ M) x ⊆ markerNeighbors F A x := by
    intro h hh
    obtain ⟨hhF, hh0, hhA, _⟩ := (mem_markerNeighbors F (A \ M) x h).mp hh
    exact (mem_markerNeighbors F A x h).mpr ⟨hhF, hh0, hhA⟩
  have hstrict : markerNeighbors F (A \ M) x ⊂ markerNeighbors F A x :=
    ⟨hsubset, fun hback => hgnot (hback hgA)⟩
  have hlt := Finset.card_lt_card hstrict
  have hbound := hdegree x hx.1
  omega



/-- A degree-`K` finite-shift graph on a clopen vertex set has a continuous
proper coloring by `K+1` colors, extended continuously to the ambient space. -/
theorem exists_continuous_marker_coloring {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (hFsymm : ∀ g ∈ F, -g ∈ F) (K : ℕ) :
    ∀ A : Set (FreeBinaryShift d), IsClopen A → MarkerDegreeBound F A K →
      ∃ c : FreeBinaryShift d → Fin (K + 1), Continuous c ∧ ProperMarkerColoring F A c := by
  classical
  induction K with
  | zero =>
    intro A _ hdegree
    refine ⟨fun _ => 0, continuous_const, ?_⟩
    intro g hg hgne x hxA hxgA
    have hmem : g ∈ markerNeighbors F A x :=
      (mem_markerNeighbors F A x g).mpr ⟨hg, hgne, hxgA⟩
    have hpos : 0 < (markerNeighbors F A x).card := Finset.card_pos.mpr ⟨g, hmem⟩
    have hbound := hdegree x hxA
    omega
  | succ K ih =>
    intro A hA hdegree
    obtain ⟨M, hM, hMsub, hMind, hMcover⟩ := exists_relative_clopen_marker F hFzero hFsymm A hA
    obtain ⟨c, hc, hproper⟩ := ih (A \ M) (hA.diff hM)
      (markerDegreeBound_diff hMsub hMcover hdegree)
    let cnew : FreeBinaryShift d → Fin (K + 1 + 1) :=
      fun x => if x ∈ M then 0 else (c x).succ
    have hsucc : Continuous (fun x => (c x).succ) :=
      (continuous_of_discreteTopology : Continuous (Fin.succ : Fin (K + 1) → Fin (K + 1 + 1))).comp hc
    have hcnew : Continuous cnew := by
      apply Continuous.if _ continuous_const hsucc
      intro x hx
      change x ∈ frontier M at hx
      rw [hM.frontier_eq] at hx
      exact False.elim hx
    refine ⟨cnew, hcnew, ?_⟩
    intro g hg hgne x hxA hxgA
    by_cases hxM : x ∈ M
    · have hxgM : shiftFree g x ∉ M := hMind g hg hgne x hxM
      simp only [cnew, if_pos hxM, if_neg hxgM, ne_eq, Fin.succ_ne_zero, not_false_eq_true]
    · by_cases hxgM : shiftFree g x ∈ M
      · simpa only [cnew, if_neg hxM, if_pos hxgM] using (Fin.succ_ne_zero (c x)).symm
      · have h := hproper g hg hgne x ⟨hxA, hxM⟩ ⟨hxgA, hxgM⟩
        simpa only [cnew, if_neg hxM, if_neg hxgM, ne_eq, Fin.succ_inj] using h





theorem continuous_markerColorConfiguration {d N : ℕ} {c : FreeBinaryShift d → Fin N}
    (hc : Continuous c) : Continuous (markerColorConfiguration c) := by
  exact continuous_pi (fun u => hc.comp (continuous_marker_shiftFree (-u)))

theorem markerColorConfiguration_equivariant {d N : ℕ} (c : FreeBinaryShift d → Fin N)
    (g : Site d) (x : FreeBinaryShift d) :
    markerColorConfiguration c (shiftFree g x) = shift g (markerColorConfiguration c x) := by
  funext u
  have heq : -u + g = -(u - g) := by abel
  simp only [markerColorConfiguration, shift, marker_shiftFree_add, heq]

theorem markerColorConfiguration_proper {d N : ℕ} {F : Finset (Site d)}
    {A : Set (FreeBinaryShift d)} {c : FreeBinaryShift d → Fin N}
    (hc : ProperMarkerColoring F A c) (x : FreeBinaryShift d) (a b : Site d)
    (ha : a ∈ markerPositions A x) (hb : b ∈ markerPositions A x)
    (hab : a ≠ b) (hnear : a - b ∈ F) :
    markerColorConfiguration c x a ≠ markerColorConfiguration c x b := by
  have heq : (a - b) + -a = -b := by abel
  have hy : shiftFree (a - b) (shiftFree (-a) x) ∈ A := by
    rw [marker_shiftFree_add, heq]
    exact hb
  have h := hc (a - b) hnear (sub_ne_zero.mpr hab) (shiftFree (-a) x) ha hy
  rw [marker_shiftFree_add, heq] at h
  exact h.symm

/-- The finite proper coloring is continuous and equivariant when read in
orbit coordinates, and separates every pair of adjacent marker positions. -/
theorem exists_equivariant_marker_coloring {d : ℕ} (F : Finset (Site d)) (hFzero : 0 ∈ F)
    (hFsymm : ∀ g ∈ F, -g ∈ F) (K : ℕ)
    (A : Set (FreeBinaryShift d)) (hA : IsClopen A) (hdegree : MarkerDegreeBound F A K) :
    ∃ c : FreeBinaryShift d → (Site d → Fin (K + 1)), Continuous c ∧
      (∀ g x, c (shiftFree g x) = shift g (c x)) ∧
      ∀ x a b, a ∈ markerPositions A x → b ∈ markerPositions A x →
        a ≠ b → a - b ∈ F → c x a ≠ c x b := by
  obtain ⟨c, hc, hproper⟩ := exists_continuous_marker_coloring F hFzero hFsymm K A hA hdegree
  exact ⟨markerColorConfiguration c, continuous_markerColorConfiguration hc,
    markerColorConfiguration_equivariant c, markerColorConfiguration_proper hproper⟩

/-- Coordinate-distance version used by the coarse rectangular construction.
Geometric packing may supply `K` independently of the scale `S`. -/
theorem exists_equivariant_lattice_marker_coloring {d : ℕ} (S K : ℕ)
    (A : Set (FreeBinaryShift d)) (hA : IsClopen A)
    (hdegree : MarkerDegreeBound (latticeCube d S) A K) :
    ∃ c : FreeBinaryShift d → (Site d → Fin (K + 1)), Continuous c ∧
      (∀ g x, c (shiftFree g x) = shift g (c x)) ∧
      ∀ x a b, a ∈ markerPositions A x → b ∈ markerPositions A x →
        a ≠ b → CoordinateDistLE S a b → c x a ≠ c x b := by
  obtain ⟨c, hc, heq, hproper⟩ := exists_equivariant_marker_coloring (latticeCube d S)
    (zero_mem_latticeCube d S) (fun _ hg => neg_mem_latticeCube hg) K A hA hdegree
  exact ⟨c, hc, heq, fun x a b ha hb hab hnear =>
    hproper x a b ha hb hab ((coordinateDistLE_iff_sub_mem_cube a b).mp hnear)⟩

end ContinuousRectangleTilings

end

/-!
# Uniformly many colors for separated lattice markers

The packing bound converts radius-`R` separation into a degree bound at
distance `K*(R+1)`. The resulting number of colors depends only on dimension
and `K`, and is independent of the marker scale `R`.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

open Set TopologicalSpace Topology







/-- A scale-independent degree estimate for the actual finite-shift graph on
the marker configurations. -/
theorem markerDegreeBound_of_lattice_separation {d R K : ℕ}
    (A : Set (FreeBinaryShift d))
    (hsep : ∀ x : FreeBinaryShift d, LatticeSeparated R (markerPositions A x)) :
    MarkerDegreeBound (latticeCube d (K * (R + 1))) A ((2 * K + 1) ^ d) := by
  classical
  intro x _
  let F := latticeCube d (K * (R + 1))
  let S := markerNeighbors F A x
  have hSsep : LatticeSeparated R (S : Set (Site d)) := by
    intro a ha b hb hab hclose
    have hpa : -a ∈ markerPositions A x := by
      change shiftFree (-(-a)) x ∈ A
      simpa only [neg_neg] using ((mem_markerNeighbors F A x a).mp ha).2.2
    have hpb : -b ∈ markerPositions A x := by
      change shiftFree (-(-b)) x ∈ A
      simpa only [neg_neg] using ((mem_markerNeighbors F A x b).mp hb).2.2
    apply hsep x (-a) hpa (-b) hpb (fun h => hab (neg_injective h))
    intro i
    change |-a i - -b i| ≤ (R : ℤ)
    rw [neg_sub_neg, abs_sub_comm]
    exact hclose i
  have hSnear : ∀ u ∈ S, CoordinateDistLE (K * (R + 1)) u (0 : Site d) := by
    intro u hu
    apply (coordinateDistLE_iff_sub_mem_cube u 0).mpr
    simpa only [sub_zero] using ((mem_markerNeighbors F A x u).mp hu).1
  exact card_le_of_separated_in_cube S 0 hSsep hSnear

/-- Given separated clopen marker sites, color every orbit continuously and
equivariantly so that nearby distinct marker sites have different colors. -/
theorem exists_uniform_marker_coloring {d R K : ℕ} (A : Set (FreeBinaryShift d))
    (hA : IsClopen A)
    (hsep : ∀ x : FreeBinaryShift d, LatticeSeparated R (markerPositions A x)) :
    ∃ c : FreeBinaryShift d → (Site d → UniformMarkerColor d K), Continuous c ∧
      (∀ g x, c (shiftFree g x) = shift g (c x)) ∧
      ∀ x a b, a ∈ markerPositions A x → b ∈ markerPositions A x → a ≠ b →
        CoordinateDistLE (K * (R + 1)) a b → c x a ≠ c x b := by
  exact exists_equivariant_lattice_marker_coloring (K * (R + 1)) ((2 * K + 1) ^ d)
    A hA (markerDegreeBound_of_lattice_separation A hsep)

/-- The separated, syndetic marker set and its uniformly finite proper
coloring can be selected together, at every scale and in every dimension. -/
theorem exists_uniform_colored_lattice_markers (d R K : ℕ) :
    ∃ A : Set (FreeBinaryShift d), IsClopen A ∧
      (∀ x : FreeBinaryShift d,
        LatticeSeparated R (markerPositions A x) ∧ LatticeSyndetic R (markerPositions A x)) ∧
      ∃ c : FreeBinaryShift d → (Site d → UniformMarkerColor d K), Continuous c ∧
        (∀ g x, c (shiftFree g x) = shift g (c x)) ∧
        ∀ x a b, a ∈ markerPositions A x → b ∈ markerPositions A x → a ≠ b →
          CoordinateDistLE (K * (R + 1)) a b → c x a ≠ c x b := by
  obtain ⟨A, hA, hpositions⟩ := exists_clopen_lattice_marker d R
  obtain ⟨c, hc, heq, hproper⟩ := exists_uniform_marker_coloring A hA (fun x => (hpositions x).1)
  exact ⟨A, hA, hpositions, c, hc, heq, hproper⟩

end ContinuousRectangleTilings

end

set_option autoImplicit false

namespace ContinuousRectangleTilings



theorem markerCode_eq_some_iff {d n : ℕ} (M : Set (FreeBinaryShift d))
    (c : FreeBinaryShift d → Site d → Fin n)
    (x : FreeBinaryShift d) (u : Site d) (k : ℕ) :
    markerCode M c x u = some k ↔ u ∈ markerPositions M x ∧ (c x u).val = k := by
  rw [← markerConfiguration_true_set M x]
  change (if markerConfiguration M x u then some (c x u).val else none) = some k ↔
    markerConfiguration M x u = true ∧ (c x u).val = k
  cases markerConfiguration M x u <;> simp


theorem markerCode_isClopen_fiber {d n : ℕ} {M : Set (FreeBinaryShift d)}
    (hM : IsClopen M) {c : FreeBinaryShift d → Site d → Fin n} (hc : Continuous c)
    (u : Site d) (k : Option ℕ) : IsClopen {x | markerCode M c x u = k} := by
  let f : FreeBinaryShift d → Bool × Fin n := fun x => (markerConfiguration M x u, c x u)
  have hf : Continuous f := ((continuous_apply u).comp (continuous_markerConfiguration hM)).prodMk
    ((continuous_apply u).comp hc)
  let S : Set (Bool × Fin n) := {a | (if a.1 then some a.2.val else none) = k}
  change IsClopen (f ⁻¹' S)
  exact ⟨(isClosed_discrete S).preimage hf, (isOpen_discrete S).preimage hf⟩

theorem markerCode_equivariant {d n : ℕ} (M : Set (FreeBinaryShift d))
    {c : FreeBinaryShift d → Site d → Fin n}
    (heq : ∀ g x, c (shiftFree g x) = shift g (c x))
    (g : Site d) (x : FreeBinaryShift d) :
    markerCode M c (shiftFree g x) = shift g (markerCode M c x) := by
  funext u
  unfold markerCode
  rw [markerConfiguration_equivariant, heq]
  rfl



namespace RegulatedFaceFamily

variable {d nearFactor gap : ℕ} (F : RegulatedFaceFamily d nearFactor gap)







end RegulatedFaceFamily


theorem exists_regulatedFaceFamily_p2mProof_2654cac030e6 (d nearFactor gap : ℕ) :
    Nonempty (RegulatedFaceFamily d nearFactor gap) := by
  let K := nearFactor + 8
  let m := 2 * (2 * K + 1) ^ d
  let room := 10 * (m + 1) * (gap + 1)
  let R := 10 * room
  let radius := K * (R + 1)
  obtain ⟨M, hM, hmarks, c, hc, heq, hproper⟩ := exists_uniform_colored_lattice_markers d R K
  have hb : m * (2 * gap + 1) < room + 1 := by
    dsimp only [room]
    nlinarith
  have hroom : gap + 1 ≤ room := by
    dsimp only [room]
    have p : 1 ≤ 10 * (m + 1) := by omega
    simpa only [one_mul] using Nat.mul_le_mul_right (gap + 1) p
  have hnear : 6 * (R + room) + nearFactor * R ≤ radius := by
    have h₁ : 6 * (R + room) ≤ 7 * R := by dsimp [R]; omega
    have h₂ : (7 + nearFactor) * R ≤ K * R :=
      Nat.mul_le_mul_right R (by dsimp [K]; omega)
    have h₃ : K * R ≤ radius := Nat.mul_le_mul_left K (Nat.le_succ R)
    calc
      _ ≤ 7 * R + nearFactor * R := Nat.add_le_add_right h₁ _
      _ = (7 + nearFactor) * R := (Nat.add_mul _ _ _).symm
      _ ≤ _ := h₂.trans h₃
  have hclose : 2 * (R + room) ≤ radius := by omega
  let code := markerCode M c
  have hmark (x : FreeBinaryShift d) :
      (⟨code x, R, radius, room, gap⟩ : FaceAdjustment d).markers = markerPositions M x := by
    ext u
    change (∃ k, code x u = some k) ↔ _
    constructor
    · rintro ⟨k, h⟩
      exact ((markerCode_eq_some_iff M c x u k).mp h).1
    · intro hu
      exact ⟨(c x u).val, (markerCode_eq_some_iff M c x u _).mpr ⟨hu, rfl⟩⟩
  refine ⟨{
    scale := R
    scale_pos := by dsimp [R]; omega
    room := room
    radius := radius
    colors := uniformMarkerColorCount d K
    packing := K
    code := code
    code_isClopen := markerCode_isClopen_fiber hM hc
    code_equivariant := markerCode_equivariant M heq
    ready := ?_
    distance_le := hnear
    gap_lt_width := by dsimp [R]; omega
    width_le := by dsimp [R]; omega }⟩
  intro x
  refine ⟨?_, ?_, ?_, le_rfl, hb, hclose, ?_⟩
  · intro s k hs
    have h : (c x s).val = k := ((markerCode_eq_some_iff M c x s k).mp hs).2
    exact h ▸ (c x s).isLt
  · rw [hmark x]
    exact (hmarks x).1
  · rw [hmark x]
    exact (hmarks x).2
  · intro s t k hs ht hclose'
    by_contra hst
    obtain ⟨hsm, hsc⟩ := (markerCode_eq_some_iff M c x s k).mp hs
    obtain ⟨htm, htc⟩ := (markerCode_eq_some_iff M c x t k).mp ht
    exact hproper x s t hsm htm hst hclose'.symm (Fin.ext (hsc.trans htc.symm))

end ContinuousRectangleTilings

theorem solution : type_of% @ContinuousRectangleTilings.exists_regulatedFaceFamily_p2mProof_2654cac030e6 := @ContinuousRectangleTilings.exists_regulatedFaceFamily_p2mProof_2654cac030e6
