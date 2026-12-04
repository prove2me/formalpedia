-- Prove2me | solution 1 for ContinuousRectangleTilings.BarCocycle.noContinuousPlanarBars
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:43:41.680479+00:00
-- url     : https://prove2.me/submissions/69be611d-dc10-4e3c-a649-035cf80dee29

import Mathlib.Tactic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.Data.ZMod.Basic
import Init
import Mathlib.Tactic.Group
import Mathlib.Data.Int.Init
import Mathlib.Topology.Order
import Mathlib.Topology.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Countable.Basic
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.List.PeriodicityLemma
import Mathlib.Data.List.Rotate
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Definitions.hex_26.hex_6b.Def_RectangleTilingsReducedWords
import Definitions.hex_19.hex_11.Def_RectangleTilingsBarPotential
import Definitions.hex_f9.hex_eb.Def_RectangleTilingsPeriodicBarRow
import Definitions.hex_4c.hex_34.Def_RectangleTilingsAdic
import Definitions.hex_db.hex_43.Def_RectangleTilingsPainting
import Definitions.hex_02.hex_3d.Def_RectangleTilingsPaintOwnership
import Definitions.hex_7d.hex_5e.Def_RectangleTilingsGreedyMarkers
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_c8.hex_25.Def_RectangleTilingsTorus
import Definitions.hex_30.hex_a9.Def_RectangleTilingsCompactTail
import Definitions.hex_3f.hex_a6.Def_RectangleTilingsLocalRules
import Definitions.hex_d3.hex_bd.Def_RectangleTilingsStageFactor
import Definitions.hex_07.hex_ca.Def_RectangleTilingsStrongIrreducibility
import Definitions.hex_fa.hex_c4.Def_RectangleTilingsCommonRoots
import Definitions.hex_f0.hex_13.Def_RectangleTilingsCyclicReduction
import Definitions.hex_f7.hex_41.Def_RectangleTilingsGridCocycle
import Definitions.hex_f6.hex_2d.Def_RectangleTilingsRowComparison
import Definitions.hex_af.hex_94.Def_RectangleTilingsBarGroup
import Definitions.hex_c3.hex_0a.Def_RectangleTilingsBarCocycle
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Theorems.hex_ef.hex_b7.Thm_ContinuousRectangleTilings_StronglyIrreducible_exists_glue_parallel_rows
import Theorems.hex_fb.hex_16.Thm_ContinuousRectangleTilings_BarCocycle_horizontal_rows_conjugate_powers
import Theorems.hex_b5.hex_49.Thm_ContinuousRectangleTilings_exists_properDisplacementColoring_extension
import Theorems.hex_98.hex_ce.Thm_ContinuousRectangleTilings_exists_paintOwner_constant_on_cube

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

/-!
# Greedy lattice markers from finitely many proper colors

At stage k all color-k sites having no earlier marker within radius R are
added simultaneously. Properness prevents collisions within one stage.
After every color has been considered the markers are separated and
syndetic. The construction is defined on arbitrary lattice colorings.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings









theorem greedyMarkerStage_covers_colors {d R : ℕ} (c : Site d → ℕ) (k : ℕ) :
    ∀ u : Site d, c u < k →
      ∃ v ∈ greedyMarkerStage R c k, CoordinateDistLE R v u := by
  classical
  induction k with
  | zero => intro u hu; omega
  | succ k ih =>
      intro u hu
      by_cases hlt : c u < k
      · obtain ⟨v, hv, hd⟩ := ih u hlt
        exact ⟨v, Or.inl hv, hd⟩
      · have hcol : c u = k := by omega
        by_cases hblocked : ∃ v ∈ greedyMarkerStage R c k, CoordinateDistLE R v u
        · obtain ⟨v, hv, hd⟩ := hblocked
          exact ⟨v, Or.inl hv, hd⟩
        · refine ⟨u, Or.inr ⟨hcol, ?_⟩, CoordinateDistLE.refl R u⟩
          intro v hv hd
          exact hblocked ⟨v, hv, hd⟩

theorem greedyMarkerStage_syndetic {d R n : ℕ} (c : Site d → ℕ)
    (hbound : ∀ u, c u < n) : LatticeSyndetic R (greedyMarkerStage R c n) := by
  intro u
  exact greedyMarkerStage_covers_colors c n u (hbound u)



private theorem greedy_distance_translate {d R : ℕ} (g a b : Site d) :
    CoordinateDistLE R (a - g) (b - g) ↔ CoordinateDistLE R a b := by
  simp only [CoordinateDistLE, Pi.sub_apply, sub_sub_sub_cancel_right]

/-- Translation covariance holds for every coloring, before any properness
or finite-color hypotheses are imposed. -/
theorem mem_greedyMarkerStage_shift {d R : ℕ} (c : Site d → ℕ)
    (g : Site d) (k : ℕ) (u : Site d) :
    u ∈ greedyMarkerStage R (shift g c) k ↔ u - g ∈ greedyMarkerStage R c k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
      change (u ∈ greedyMarkerStage R (shift g c) k ∨
        (c (u - g) = k ∧ ∀ v ∈ greedyMarkerStage R (shift g c) k,
          ¬ CoordinateDistLE R v u)) ↔
        (u - g ∈ greedyMarkerStage R c k ∨
        (c (u - g) = k ∧ ∀ v ∈ greedyMarkerStage R c k,
          ¬ CoordinateDistLE R v (u - g)))
      rw [ih]
      constructor
      · rintro (hu | ⟨hcol, hnone⟩)
        · exact Or.inl hu
        · refine Or.inr ⟨hcol, ?_⟩
          intro v hv hd
          have hvg : v + g ∈ greedyMarkerStage R (shift g c) k :=
            (ih (v + g)).mpr (by simpa only [add_sub_cancel_right] using hv)
          apply hnone (v + g) hvg
          exact (greedy_distance_translate g (v + g) u).mp
            (by simpa only [add_sub_cancel_right] using hd)
      · rintro (hu | ⟨hcol, hnone⟩)
        · exact Or.inl hu
        · refine Or.inr ⟨hcol, ?_⟩
          intro v hv hd
          exact hnone (v - g) ((ih v).mp hv) ((greedy_distance_translate g v u).mpr hd)

end ContinuousRectangleTilings

/-!
# Strong irreducibility under finite-window maps

Two desired output patterns lift to input patterns on the corresponding
supports expanded by the window. Enlarging the forbidden displacement set
ensures that these expanded supports can still be amalgamated.

The proper-coloring example extends partial colorings by greedy recursion
and uses this extension to amalgamate two separated proper patterns.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings







/-- Strong irreducibility passes to an image under a uniform finite-window map. -/
theorem StronglyIrreducible.image_of_hasBlockWindowOn {d : ℕ} {A B : Type*}
    {X : Set (Site d → A)} {f : (Site d → A) → (Site d → B)}
    {window : Finset (Site d)} (hX : StronglyIrreducible X)
    (hf : HasBlockWindowOn f X window) : StronglyIrreducible (f '' X) := by
  classical
  obtain ⟨gap, hgap⟩ := hX
  let expand (U : Finset (Site d)) := (U ×ˢ window).image (fun p => p.1 + p.2)
  let enlargedGap := (gap ×ˢ (window ×ˢ window)).image (fun p => p.1 - p.2.1 + p.2.2)
  have memExpand (U : Finset (Site d)) (u w : Site d) (hu : u ∈ U) (hw : w ∈ window) :
      u + w ∈ expand U :=
    Finset.mem_image.mpr ⟨(u, w), Finset.mk_mem_product hu hw, rfl⟩
  refine ⟨enlargedGap, ?_⟩
  rintro U V hsep _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hexpanded : DisplacementSeparated gap (expand U) (expand V) := by
    intro a ha b hb hab
    obtain ⟨⟨u, w⟩, huw, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨⟨v, w'⟩, hvw', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hu, hw⟩ := Finset.mem_product.mp huw
    obtain ⟨hv, hw'⟩ := Finset.mem_product.mp hvw'
    apply hsep u hu v hv
    apply Finset.mem_image.mpr
    refine ⟨((u + w) - (v + w'), w, w'), ?_, ?_⟩
    · exact Finset.mk_mem_product hab (Finset.mk_mem_product hw hw')
    · change ((u + w) - (v + w')) - w + w' = u - v
      abel
  obtain ⟨z, hz, hzx, hzy⟩ := hgap (expand U) (expand V) hexpanded x hx y hy
  refine ⟨f z, ⟨z, hz, rfl⟩, ?_, ?_⟩
  · intro u hu
    apply hf u z hz x hx
    intro w hw
    exact hzx (memExpand U u w hu hw)
  · intro v hv
    apply hf v z hz y hy
    intro w hw
    exact hzy (memExpand V v w hv hw)





theorem shift_mem_properDisplacementColorings {d m : ℕ} {neighbors : Finset (Site d)}
    {x : Site d → Fin m} (hx : x ∈ properDisplacementColorings neighbors m) (g : Site d) :
    shift g x ∈ properDisplacementColorings neighbors m := by
  intro u _ v _ huv
  apply hx (u - g) (Set.mem_univ _) (v - g) (Set.mem_univ _)
  rwa [show (u - g) - (v - g) = u - v by abel]

theorem isClosed_properDisplacementColorings {d : ℕ} (neighbors : Finset (Site d)) (m : ℕ) :
    IsClosed (properDisplacementColorings neighbors m) := by
  have hset : properDisplacementColorings neighbors m =
      ⋂ u : Site d, ⋂ v : Site d, ⋂ _ : u - v ∈ neighbors,
        {x : Site d → Fin m | x u ≠ x v} := by
    ext x
    simp [properDisplacementColorings, IsProperDisplacementColoringOn]
  rw [hset]
  refine isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ => ?_
  have hpair : Continuous (fun x : Site d → Fin m => (x u, x v)) :=
    (continuous_apply u).prodMk (continuous_apply v)
  exact (isClosed_discrete {p : Fin m × Fin m | p.1 ≠ p.2}).preimage hpair



theorem properDisplacementColorings_nonempty {V : Type*} [AddCommGroup V] [Encodable V]
    {m : ℕ} {neighbors : Finset V}
    (hzero : 0 ∉ neighbors) (hsymm : ∀ w ∈ neighbors, -w ∈ neighbors)
    (hm : neighbors.card < m) : (properDisplacementColorings neighbors m).Nonempty := by
  have hpos : 0 < m := (Nat.zero_le _).trans_lt hm
  have hseed : IsProperDisplacementColoringOn neighbors ∅ (fun _ => (⟨0, hpos⟩ : Fin m)) :=
    fun _ hu => False.elim hu
  obtain ⟨x, hx, _⟩ := exists_properDisplacementColoring_extension hzero hsymm hm hseed
  exact ⟨x, hx⟩

theorem properDisplacementColorings_stronglyIrreducible {d m : ℕ}
    {neighbors : Finset (Site d)} (hzero : 0 ∉ neighbors)
    (hsymm : ∀ w ∈ neighbors, -w ∈ neighbors) (hm : neighbors.card < m) :
    StronglyIrreducible (properDisplacementColorings neighbors m) := by
  classical
  refine ⟨insert 0 neighbors, ?_⟩
  intro U V hsep x hx y hy
  let seed (u : Site d) : Fin m := if u ∈ U then x u else y u
  have hU (u : Site d) (hu : u ∈ U) : seed u = x u := by simp [seed, hu]
  have hV (v : Site d) (hv : v ∈ V) : seed v = y v := by
    have hnot : v ∉ U := fun hu => hsep v hu v hv (by simp)
    simp [seed, hnot]
  have hseed : IsProperDisplacementColoringOn neighbors (↑(U ∪ V) : Set (Site d)) seed := by
    intro u hu v hv huv
    rcases Finset.mem_union.mp hu with hu | hu <;> rcases Finset.mem_union.mp hv with hv | hv
    · rw [hU u hu, hU v hv]
      exact hx u (Set.mem_univ _) v (Set.mem_univ _) huv
    · exact False.elim (hsep u hu v hv (Finset.mem_insert_of_mem huv))
    · have hvu : v - u ∈ neighbors := by simpa only [neg_sub] using hsymm _ huv
      exact False.elim (hsep v hv u hu (Finset.mem_insert_of_mem hvu))
    · rw [hV u hu, hV v hv]
      exact hy u (Set.mem_univ _) v (Set.mem_univ _) huv
  obtain ⟨z, hz, hmatch⟩ := exists_properDisplacementColoring_extension hzero hsymm hm hseed
  refine ⟨z, hz, ?_, ?_⟩
  · intro u hu
    exact (hmatch (Finset.mem_union_left V hu)).trans (hU u hu)
  · intro v hv
    exact (hmatch (Finset.mem_union_right U hv)).trans (hV v hv)

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings

theorem mem_greedyMarkerStage_congr {d R k : ℕ} {c c' : Site d → ℕ} (u : Site d)
    (h : ∀ v, CoordinateDistLE (k * R) v u → c v = c' v) :
    u ∈ greedyMarkerStage R c k ↔ u ∈ greedyMarkerStage R c' k := by
  induction k generalizing u with
  | zero => rfl
  | succ k ih =>
    have hr : R ≤ (k + 1) * R := by rw [Nat.succ_mul]; omega
    have hprev : k * R ≤ (k + 1) * R := Nat.mul_le_mul_right R (Nat.le_succ k)
    have hself := h u ((CoordinateDistLE.refl R u).mono hr)
    have hu := ih u (fun v hv => h v (hv.mono hprev))
    have hnear (v : Site d) (hv : CoordinateDistLE R v u) :
        v ∈ greedyMarkerStage R c k ↔ v ∈ greedyMarkerStage R c' k :=
      ih v (fun t ht => h t (by simpa only [Nat.succ_mul] using ht.triangle hv))
    change (u ∈ greedyMarkerStage R c k ∨
        (c u = k ∧ ∀ v ∈ greedyMarkerStage R c k, ¬ CoordinateDistLE R v u)) ↔
      (u ∈ greedyMarkerStage R c' k ∨
        (c' u = k ∧ ∀ v ∈ greedyMarkerStage R c' k, ¬ CoordinateDistLE R v u))
    rw [hu, hself]
    constructor
    · rintro (he | ⟨hc, hno⟩)
      · exact Or.inl he
      · refine Or.inr ⟨hc, ?_⟩
        intro v hv hdist
        exact hno v ((hnear v hdist).mpr hv) hdist
    · rintro (he | ⟨hc, hno⟩)
      · exact Or.inl he
      · refine Or.inr ⟨hc, ?_⟩
        intro v hv hdist
        exact hno v ((hnear v hdist).mp hv) hdist



theorem existsUnique_paintOwner {d R n : ℕ} {c : Site d → ℕ}
    (hc : ProperLatticeColoring (2 * R) c) (hn : ∀ s, c s < n) (u : Site d) :
    ∃! s, PaintOwns R n c u s := by
  let chart := markerChart (greedyMarkerStage R c n) R u
  have hne : chart.Nonempty := by
    obtain ⟨s, hs, hsu⟩ := greedyMarkerStage_syndetic c hn u
    exact ⟨s, mem_markerChart.mpr ⟨hs, hsu⟩⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image chart c hne
  obtain ⟨hsm, hsu⟩ := mem_markerChart.mp hs
  refine ⟨s, ⟨hsm, hsu, fun t ht htu => hmin t (mem_markerChart.mpr ⟨ht, htu⟩)⟩, ?_⟩
  intro t ht
  by_contra hne
  have heq : c t = c s := Nat.le_antisymm (ht.2.2 s hsm hsu)
    (hmin t (mem_markerChart.mpr ⟨ht.1, ht.2.1⟩))
  have hnear : CoordinateDistLE (2 * R) t s :=
    (ht.2.1.triangle hsu.symm).mono (by omega)
  exact hc t s hne hnear heq





theorem paintOwner_spec {d R n : ℕ} {c : Site d → ℕ}
    (hc : ProperLatticeColoring (2 * R) c) (hn : ∀ s, c s < n) (u : Site d) :
    PaintOwns R n c u (paintOwner R n c u) := by
  have h := existsUnique_paintOwner hc hn u
  simp only [paintOwner, chooseUniqueMarker, dif_pos h]
  exact h.exists.choose_spec

theorem paintOwns_congr {d R n : ℕ} {c c' : Site d → ℕ} (u s : Site d)
    (h : ∀ v, CoordinateDistLE ((n + 1) * R) v u → c v = c' v) :
    PaintOwns R n c u s ↔ PaintOwns R n c' u s := by
  have he (t : Site d) (ht : CoordinateDistLE R t u) :
      t ∈ greedyMarkerStage R c n ↔ t ∈ greedyMarkerStage R c' n :=
    mem_greedyMarkerStage_congr t (fun v hv => h v (by
      simpa only [Nat.succ_mul] using hv.triangle ht))
  have hr : R ≤ (n + 1) * R := by rw [Nat.succ_mul]; omega
  constructor
  · rintro ⟨hs, hsu, hmin⟩
    refine ⟨(he s hsu).mp hs, hsu, ?_⟩
    intro t ht htu
    rw [← h s (hsu.mono hr), ← h t (htu.mono hr)]
    exact hmin t ((he t htu).mpr ht) htu
  · rintro ⟨hs, hsu, hmin⟩
    refine ⟨(he s hsu).mpr hs, hsu, ?_⟩
    intro t ht htu
    rw [h s (hsu.mono hr), h t (htu.mono hr)]
    exact hmin t ((he t htu).mp ht) htu

theorem paintOwner_congr {d R n : ℕ} {c c' : Site d → ℕ} (u : Site d)
    (h : ∀ v, CoordinateDistLE ((n + 1) * R) v u → c v = c' v) :
    paintOwner R n c u = paintOwner R n c' u := by
  classical
  have he : PaintOwns R n c u = PaintOwns R n c' u :=
    funext fun s => propext (paintOwns_congr u s h)
  exact congrArg (fun P => chooseUniqueMarker P u) he

end ContinuousRectangleTilings

/-!
# The q-adic parity configuration

The arithmetic construction used for a compact free orbit closure. The base
`q` need not be prime. The depth of a nonzero lattice point is the first
positive exponent for which it leaves the coordinatewise divisibility kernel.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings









theorem AdicDivisible.mono {d q k l : ℕ} {u : Site d}
    (hu : AdicDivisible q k u) (hlk : l ≤ k) : AdicDivisible q l u := by
  intro i
  exact (Int.natCast_dvd_natCast.mpr (pow_dvd_pow q hlk)).trans (hu i)

theorem AdicDivisible.add {d q k : ℕ} {u v : Site d}
    (hu : AdicDivisible q k u) (hv : AdicDivisible q k v) :
    AdicDivisible q k (u + v) := fun i => dvd_add (hu i) (hv i)

theorem AdicDivisible.sub {d q k : ℕ} {u v : Site d}
    (hu : AdicDivisible q k u) (hv : AdicDivisible q k v) :
    AdicDivisible q k (u - v) := fun i => dvd_sub (hu i) (hv i)



theorem adicDivisible_add_iff {d q k : ℕ} {u v : Site d}
    (hv : AdicDivisible q k v) :
    AdicDivisible q k (u + v) ↔ AdicDivisible q k u := by
  constructor
  · intro h
    have hs := h.sub hv
    simpa only [add_sub_cancel_right] using hs
  · exact fun h => h.add hv













theorem adicDepth_le_of_exit {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u : Site d} {k : ℕ} (hexit : ¬ AdicDivisible q k u) : adicDepth q hq u ≤ k := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact hexit (adicDivisible_zero q k)
  simpa only [adicDepth, dif_neg hu] using Nat.find_min' (exists_adic_exit q hq hu) hexit



/-- Outside the `q^k` kernel, translation by a member of that kernel preserves
the entire first-exit depth, and therefore preserves its parity. -/
theorem adicDepth_add_of_divisible {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    {u v : Site d} {k : ℕ} (hu : ¬ AdicDivisible q k u)
    (hv : AdicDivisible q k v) : adicDepth q hq (u + v) = adicDepth q hq u := by
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (adicDivisible_zero q k)
  have hle := adicDepth_le_of_exit q hq hu
  apply adicDepth_eq_of_first_exit q hq
  · intro h
    exact adicDepth_exit q hq hu0 ((adicDivisible_add_iff (hv.mono hle)).mp h)
  · intro l hl
    exact (adicDepth_divisible_before q hq hl).add (hv.mono (Nat.le_trans hl.le hle))







theorem adicParity_succ_ne (k : ℕ) : adicParity (k + 1) ≠ adicParity k := by
  have hlt : k % 2 < 2 := Nat.mod_lt _ (by decide)
  have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hcases with h | h <;> simp [adicParity, Nat.add_mod, h]











theorem adicDivisible_point {d : ℕ} (q k : ℕ) (i : Fin d) :
    AdicDivisible q k (adicPoint q k i) := by
  intro j
  by_cases hj : j = i
  · subst j
    simp [adicPoint]
  · simp [adicPoint, hj]

theorem not_adicDivisible_point_succ {d : ℕ} (q : ℕ) (hq : 2 ≤ q)
    (k : ℕ) (i : Fin d) : ¬ AdicDivisible q (k + 1) (adicPoint q k i) := by
  intro h
  have hcast : ((q ^ (k + 1) : ℕ) : ℤ) ∣ ((q ^ k : ℕ) : ℤ) := by
    simpa only [adicPoint, Pi.single_eq_same] using h i
  have hdiv : q ^ (k + 1) ∣ q ^ k := Int.natCast_dvd_natCast.mp hcast
  have hpos : 0 < q ^ k := pow_pos (by omega : 0 < q) k
  have hle : q ^ (k + 1) ≤ q ^ k := Nat.le_of_dvd hpos hdiv
  have hlt : q ^ k < q ^ (k + 1) := Nat.pow_lt_pow_right (by omega : 1 < q) (by omega)
  exact (not_le_of_gt hlt) hle

theorem adicDepth_point {d : ℕ} (q : ℕ) (hq : 2 ≤ q) (k : ℕ) (i : Fin d) :
    adicDepth q hq (adicPoint q k i) = k + 1 := by
  apply adicDepth_eq_of_first_exit q hq (not_adicDivisible_point_succ q hq k i)
  intro l hl
  exact (adicDivisible_point q k i).mono (by omega)

/-- A residue class one level deeper than a nonzero shift distinguishes its
parity from the parity after subtracting that shift. -/
theorem adicConfiguration_sub_ne_of_congruent_point {d : ℕ}
    (q : ℕ) (hq : 2 ≤ q) {g u : Site d} (hg : g ≠ 0) (i : Fin d)
    (hcong : AdicDivisible q (adicDepth q hq g + 1)
      (u - adicPoint q (adicDepth q hq g) i)) :
    adicConfiguration q hq (u - g) ≠ adicConfiguration q hq u := by
  let r := adicDepth q hq g
  let a := adicPoint q r i
  have ha : ¬ AdicDivisible q (r + 1) a := not_adicDivisible_point_succ q hq r i
  have hcong' : AdicDivisible q (r + 1) (u - a) := hcong
  have hdepth_u : adicDepth q hq u = r + 1 := by
    have h := adicDepth_add_of_divisible q hq ha hcong'
    have heq : a + (u - a) = u := by abel
    rw [heq] at h
    exact h.trans (adicDepth_point q hq r i)
  have hu : AdicDivisible q r u := by
    have h := (hcong'.mono (Nat.le_succ r)).add (adicDivisible_point q r i)
    change AdicDivisible q r ((u - a) + a) at h
    have heq : (u - a) + a = u := by abel
    simpa only [heq] using h
  have hgneg : ¬ AdicDivisible q r (-g) := by
    simpa only [adicDivisible_neg_iff] using adicDepth_exit q hq hg
  have hdepth_sub : adicDepth q hq (u - g) = r := by
    calc
      adicDepth q hq (u - g) = adicDepth q hq (-g + u) := by congr 1; abel
      _ = adicDepth q hq (-g) := adicDepth_add_of_divisible q hq hgneg hu
      _ = r := adicDepth_neg q hq g
  change adicParity (adicDepth q hq (u - g)) ≠ adicParity (adicDepth q hq u)
  rw [hdepth_sub, hdepth_u]
  exact (adicParity_succ_ne r).symm

/-- One finite cube contains representatives of every coordinatewise residue
class modulo any positive integer. -/
theorem exists_finite_residue_representatives (d m : ℕ) (hm : 0 < m) :
    ∃ W : Finset (Site d), ∀ z : Site d, ∃ w ∈ W, ∀ i,
      (m : ℤ) ∣ w i - z i := by
  classical
  let embed : (Fin d → Fin m) → Site d := fun w i => ((w i).val : ℤ)
  refine ⟨Finset.univ.image embed, ?_⟩
  intro z
  have hres (i : Fin d) : ∃ n : ℕ, (n : ℤ) < (m : ℤ) ∧
      Int.ModEq (m : ℤ) (n : ℤ) (z i) :=
    Int.existsUnique_equiv_nat (z i) (by exact_mod_cast hm)
  choose n hn hmod using hres
  let w : Fin d → Fin m := fun i => ⟨n i, by exact_mod_cast hn i⟩
  refine ⟨embed w, Finset.mem_image.mpr ⟨w, Finset.mem_univ w, rfl⟩, ?_⟩
  intro i
  exact Int.modEq_iff_dvd.mp (hmod i).symm

/-- Every nonzero shift is separated from every translate of the q-adic
configuration by a common finite set of coordinates. -/
theorem adicConfiguration_finite_separation {d : ℕ} (q : ℕ) (hq : 2 ≤ q) :
    ∀ g : Site d, g ≠ 0 → ∃ W : Finset (Site d), ∀ t : Site d,
      ∃ w ∈ W, shift t (adicConfiguration q hq) (w - g) ≠
        shift t (adicConfiguration q hq) w := by
  intro g hg
  obtain ⟨i, _⟩ := Function.ne_iff.mp hg
  let r := adicDepth q hq g
  let a := adicPoint q r i
  let m := q ^ (r + 1)
  obtain ⟨W, hW⟩ := exists_finite_residue_representatives d m
    (pow_pos (by omega : 0 < q) _)
  refine ⟨W, ?_⟩
  intro t
  obtain ⟨w, hw, hwres⟩ := hW (t + a)
  have hcong : AdicDivisible q (r + 1) ((w - t) - a) := by
    intro j
    simpa only [m, Pi.add_apply, Pi.sub_apply, sub_sub] using hwres j
  have hdiff := adicConfiguration_sub_ne_of_congruent_point q hq hg i hcong
  refine ⟨w, hw, ?_⟩
  change adicConfiguration q hq ((w - g) - t) ≠ adicConfiguration q hq (w - t)
  have heq : (w - g) - t = (w - t) - g := by abel
  rw [heq]
  exact hdiff

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings

private theorem paintDistance_sub_iff {d R : ℕ} (g a b : Site d) :
    CoordinateDistLE R (a - g) (b - g) ↔ CoordinateDistLE R a b := by
  simp only [CoordinateDistLE, Pi.sub_apply, sub_sub_sub_cancel_right]

private theorem paintOwns_shift_iff {d R n : ℕ} (c : Site d → ℕ) (g u s : Site d) :
    PaintOwns R n (shift g c) u s ↔ PaintOwns R n c (u - g) (s - g) := by
  rw [PaintOwns, PaintOwns, mem_greedyMarkerStage_shift, ← paintDistance_sub_iff g s u]
  constructor
  · rintro ⟨hs, hsu, hmin⟩
    refine ⟨hs, hsu, ?_⟩
    intro t ht htu
    have hm : t + g ∈ greedyMarkerStage R (shift g c) n :=
      (mem_greedyMarkerStage_shift c g n (t + g)).mpr (by simpa using ht)
    have hd : CoordinateDistLE R (t + g) u :=
      (paintDistance_sub_iff g (t + g) u).mp (by simpa using htu)
    simpa [shift] using hmin (t + g) hm hd
  · rintro ⟨hs, hsu, hmin⟩
    refine ⟨hs, hsu, ?_⟩
    intro t ht htu
    exact hmin (t - g) ((mem_greedyMarkerStage_shift c g n t).mp ht)
      ((paintDistance_sub_iff g t u).mpr htu)

theorem paintOwner_shift {d R n : ℕ} {c : Site d → ℕ}
    (hc : ProperLatticeColoring (2 * R) c) (hn : ∀ s, c s < n) (g u : Site d) :
    paintOwner R n (shift g c) u = paintOwner R n c (u - g) + g := by
  have hproper : ProperLatticeColoring (2 * R) (shift g c) := by
    intro s t hst hd
    apply hc (s - g) (t - g) _ ((paintDistance_sub_iff g s t).mpr hd)
    intro he
    apply hst
    simpa using congrArg (fun v : Site d => v + g) he
  have hleft := (paintOwns_shift_iff c g u _).mp
    (paintOwner_spec hproper (fun s => hn (s - g)) u)
  have hright := paintOwner_spec hc hn (u - g)
  have he := (existsUnique_paintOwner hc hn (u - g)).unique hleft hright
  rw [← he, sub_add_cancel]







private theorem paintNeighbors_symmetric {d R : ℕ} :
    ∀ g ∈ paintNeighbors d R, -g ∈ paintNeighbors d R := by
  intro g hg
  obtain ⟨h0, hc⟩ := Finset.mem_erase.mp hg
  exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr h0, neg_mem_latticeCube hc⟩

theorem paintInputs_nonempty (d R : ℕ) : (paintInputs d R).Nonempty :=
  properDisplacementColorings_nonempty (by simp [paintNeighbors])
    paintNeighbors_symmetric (Nat.lt_succ_self _)

theorem paintInputs_stronglyIrreducible (d R : ℕ) : StronglyIrreducible (paintInputs d R) :=
  properDisplacementColorings_stronglyIrreducible (by simp [paintNeighbors])
    paintNeighbors_symmetric (Nat.lt_succ_self _)

theorem paintInputs_proper {d R : ℕ} {c : Site d → Fin (paintColorCount d R)}
    (hc : c ∈ paintInputs d R) : ProperLatticeColoring (2 * R) (fun s => (c s).val) := by
  intro u v hne huv heq
  apply hc u (Set.mem_univ _) v (Set.mem_univ _) _
  · exact Fin.ext heq
  · exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne,
      (coordinateDistLE_iff_sub_mem_cube u v).mp huv⟩



theorem paintedConfiguration_shift {d R : ℕ} (h : Site d → Bool)
    {c : Site d → Fin (paintColorCount d R)} (hc : c ∈ paintInputs d R) (g : Site d) :
    paintedConfiguration R h (shift g c) = shift g (paintedConfiguration R h c) := by
  funext u
  have he := paintOwner_shift (paintInputs_proper hc) (fun v => (c v).isLt) g u
  unfold paintedConfiguration
  change h (u - paintOwner R (paintColorCount d R) (shift g (fun v => (c v).val)) u) =
    h (u - g - paintOwner R (paintColorCount d R) (fun v => (c v).val) (u - g))
  rw [he]
  congr 1
  abel

theorem paintedConfiguration_hasBlockWindow {d : ℕ} (R : ℕ) (h : Site d → Bool) :
    HasBlockWindowOn (paintedConfiguration R h) Set.univ
      (latticeCube d ((paintColorCount d R + 1) * R)) := by
  intro u c _ c' _ hc
  unfold paintedConfiguration
  rw [paintOwner_congr u]
  intro v hv
  have hm := (coordinateDistLE_iff_sub_mem_cube v u).mp hv
  have he := hc (v - u) hm
  rw [show u + (v - u) = v by abel] at he
  exact congrArg Fin.val he



theorem paintingStage_nonempty {d : ℕ} (h : Site d → Bool) (R : ℕ) :
    (paintingStage h R).Nonempty :=
  (paintInputs_nonempty d R).image _

theorem paintingStage_shift {d : ℕ} (h : Site d → Bool) (R : ℕ) (g : Site d) :
    Set.MapsTo (shift g) (paintingStage h R) (paintingStage h R) := by
  rintro _ ⟨c, hc, rfl⟩
  exact ⟨shift g c, shift_mem_properDisplacementColorings hc g,
    paintedConfiguration_shift h hc g⟩

theorem paintingStage_stronglyIrreducible {d : ℕ} (h : Site d → Bool) (R : ℕ) :
    StronglyIrreducible (paintingStage h R) :=
  (paintInputs_stronglyIrreducible d R).image_of_hasBlockWindowOn (fun u x _ y _ =>
    paintedConfiguration_hasBlockWindow R h u x (Set.mem_univ _) y (Set.mem_univ _))

theorem continuous_paintedConfiguration {d : ℕ} (R : ℕ) (h : Site d → Bool) :
    Continuous (paintedConfiguration R h) := by
  classical
  let W := latticeCube d ((paintColorCount d R + 1) * R)
  apply continuous_pi
  intro u
  let C (x : Site d → Fin (paintColorCount d R)) :
      Set (Site d → Fin (paintColorCount d R)) :=
    ⋂ w ∈ W, {y | y (u + w) = x (u + w)}
  have hopen (x : Site d → Fin (paintColorCount d R)) : IsOpen (C x) := by
    apply isOpen_biInter_finset
    intro w _
    change IsOpen ((fun y : Site d → Fin (paintColorCount d R) => y (u + w)) ⁻¹'
      ({x (u + w)} : Set (Fin (paintColorCount d R))))
    exact (isOpen_discrete _).preimage (continuous_apply (u + w))
  have hself (x : Site d → Fin (paintColorCount d R)) : x ∈ C x :=
    Set.mem_iInter₂.mpr fun _ _ => rfl
  have hconst (x y : Site d → Fin (paintColorCount d R)) (hy : y ∈ C x) :
      paintedConfiguration R h x u = paintedConfiguration R h y u :=
    paintedConfiguration_hasBlockWindow R h u x (Set.mem_univ _) y (Set.mem_univ _)
      (fun w hw => (Set.mem_iInter₂.mp hy w hw).symm)
  apply continuous_def.mpr
  intro V _
  have hV : (fun x => paintedConfiguration R h x u) ⁻¹' V =
      ⋃ x ∈ (fun x => paintedConfiguration R h x u) ⁻¹' V, C x := by
    ext y
    constructor
    · intro hy
      exact Set.mem_iUnion₂.mpr ⟨y, hy, hself y⟩
    · intro hy
      obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hy
      change paintedConfiguration R h x u ∈ V at hx
      change paintedConfiguration R h y u ∈ V
      rwa [← hconst x y hxy]
  rw [hV]
  exact isOpen_biUnion fun x _ => hopen x

theorem paintingStage_isCompact {d : ℕ} (h : Site d → Bool) (R : ℕ) :
    IsCompact (paintingStage h R) :=
  (isClosed_properDisplacementColorings (paintNeighbors d R) (paintColorCount d R)).isCompact.image
    (continuous_paintedConfiguration R h)

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- A sufficiently large period preserves the nonzero local displacements
used by the input palette. -/
private theorem quotient_ne_zero_of_mem_paintNeighbors {d R m : ℕ}
    (hm : 2 * R < m) {g : Site d} (hg : g ∈ paintNeighbors d R) :
    torusQuotient d m g ≠ 0 := by
  intro he
  obtain ⟨hnz, hcube⟩ := Finset.mem_erase.mp hg
  apply hnz
  funext i
  have hi : (g i : ZMod m) = 0 := congrFun he i
  have hdiv := (ZMod.intCast_zmod_eq_zero_iff_dvd (g i) m).mp hi
  by_contra hn
  have hmin := Int.natAbs_le_of_dvd_ne_zero hdiv hn
  have hmax := abs_le.mp ((mem_latticeCube g).mp hcube i)
  simp only [Int.natAbs_natCast] at hmin
  omega

/-- Proper painted-stage inputs have points periodic modulo every sufficiently
large common period. -/
theorem exists_periodic_paintInput (d R m : ℕ) (hm : 2 * R < m) :
    ∃ c ∈ paintInputs d R, ∀ g : Site d,
      torusQuotient d m g = 0 → shift g c = c := by
  classical
  letI : NeZero m := ⟨by omega⟩
  letI : Encodable (TorusSite d m) := (Fintype.truncEncodable (TorusSite d m)).out
  let Q := torusQuotient d m
  let D := (paintNeighbors d R).image Q
  have hzero : 0 ∉ D := by
    intro hz
    obtain ⟨g, hg, he⟩ := Finset.mem_image.mp hz
    exact quotient_ne_zero_of_mem_paintNeighbors hm hg he
  have hsymm : ∀ g ∈ D, -g ∈ D := by
    intro v hv
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hg0, hgc⟩ := Finset.mem_erase.mp hg
    exact Finset.mem_image.mpr ⟨-g, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hg0,
      neg_mem_latticeCube hgc⟩, Q.map_neg g⟩
  have hcard : D.card < paintColorCount d R :=
    Nat.lt_succ_of_le Finset.card_image_le
  obtain ⟨c, hc⟩ := properDisplacementColorings_nonempty hzero hsymm hcard
  refine ⟨c ∘ Q, ?_, ?_⟩
  · intro a _ b _ hab
    apply hc (Q a) (Set.mem_univ _) (Q b) (Set.mem_univ _)
    exact Finset.mem_image.mpr ⟨a - b, hab, Q.map_sub a b⟩
  · intro g hg
    funext u
    change c (Q (u - g)) = c (Q u)
    rw [Q.map_sub, show Q g = 0 from hg, sub_zero]

theorem paintingStage_has_periodic (d R m : ℕ) (h : Site d → Bool) (hm : 2 * R < m) :
    ∃ x ∈ paintingStage h R, ∀ g : Site d,
      torusQuotient d m g = 0 → shift g x = x := by
  obtain ⟨c, hc, hper⟩ := exists_periodic_paintInput d R m hm
  refine ⟨paintedConfiguration R h c, ⟨c, hc, rfl⟩, ?_⟩
  intro g hg
  rw [← paintedConfiguration_shift h hc, hper g hg]

end ContinuousRectangleTilings

/-!
# Eventual shift witnesses for painted marker configurations

A bounded chart contains all markers that can cover an inner cube. By
avoiding their coordinate endpoints we find a cube with constant ownership,
where the painted configuration is a translate of the seed.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings



private theorem exists_finite_window_radius {d : ℕ} (V : Finset (Site d)) :
    ∃ L : ℕ, ∀ w ∈ V, CoordinateDistLE L w 0 := by
  let radius (w : Site d) := (Finset.univ : Finset (Fin d)).sup (fun i => (w i).natAbs)
  refine ⟨V.sup radius, ?_⟩
  intro w hw i
  have hcoord : (w i).natAbs ≤ radius w :=
    Finset.le_sup (f := fun j : Fin d => (w j).natAbs) (Finset.mem_univ i)
  have hbound := hcoord.trans (Finset.le_sup hw : radius w ≤ V.sup radius)
  simpa only [Pi.zero_apply, sub_zero, ← Int.natCast_natAbs] using
    (show ((w i).natAbs : ℤ) ≤ ((V.sup radius : ℕ) : ℤ) by exact_mod_cast hbound)

/-- Finite shift witnesses for all translates of a seed become uniform
finite witnesses on all sufficiently late painted stages. -/
theorem paintingStage_eventual_finite_separation {d : ℕ} (h : Site d → Bool)
    (hsep : ∀ g : Site d, g ≠ 0 → ∃ W : Finset (Site d), ∀ a : Site d,
      ∃ w ∈ W, shift a h (w - g) ≠ shift a h w) :
    ∀ g : Site d, g ≠ 0 → ∃ (W : Finset (Site d)) (N : ℕ),
      ∀ R ≥ N, ∀ x ∈ paintingStage h R, ∃ w ∈ W, x (w - g) ≠ x w := by
  classical
  intro g hg
  obtain ⟨W, hW⟩ := hsep g hg
  let offsets := W ∪ W.image (fun w => w - g)
  obtain ⟨L, hL⟩ := exists_finite_window_radius offsets
  let room := 2 * 5 ^ d * (2 * L + 1)
  let S := room + L
  refine ⟨latticeCube d S, S, ?_⟩
  intro R hR x hx
  obtain ⟨c, hc, rfl⟩ := hx
  let owner := paintOwner R (paintColorCount d R) (fun v => (c v).val)
  obtain ⟨t, ht, hconst⟩ := exists_paintOwner_constant_on_cube (paintInputs_proper hc)
    (fun v => (c v).isLt) L hR
  change ∀ u, CoordinateDistLE L u t → owner u = owner t at hconst
  obtain ⟨w, hw, hwitness⟩ := hW (owner t - t)
  have hnear₁ : CoordinateDistLE L (t + w) t := by
    simpa only [add_zero] using
      (CoordinateDistLE.add_left_iff t w 0).mpr (hL w (Finset.mem_union_left _ hw))
  have hnear₂ : CoordinateDistLE L (t + w - g) t := by
    rw [show t + w - g = t + (w - g) by abel]
    simpa only [add_zero] using (CoordinateDistLE.add_left_iff t (w - g) 0).mpr
      (hL (w - g) (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun v => v - g) hw)))
  have hsite : CoordinateDistLE S (t + w) 0 := (hnear₁.triangle ht).mono (by dsimp [S, room]; omega)
  refine ⟨t + w, ?_, ?_⟩
  · simpa only [sub_zero] using (coordinateDistLE_iff_sub_mem_cube (t + w) 0).mp hsite
  · change h (t + w - g - owner (t + w - g)) ≠ h (t + w - owner (t + w))
    rw [hconst _ hnear₂, hconst _ hnear₁]
    rw [show t + w - g - owner t = (w - g) - (owner t - t) by abel,
      show t + w - owner t = w - (owner t - t) by abel]
    exact hwitness

theorem adicPaintingStage_eventual_finite_separation {d : ℕ} :
    ∀ g : Site d, g ≠ 0 → ∃ (W : Finset (Site d)) (N : ℕ),
      ∀ R ≥ N, ∀ x ∈ paintingStage (adicConfiguration 2 (by decide)) R,
        ∃ w ∈ W, x (w - g) ≠ x w :=
  paintingStage_eventual_finite_separation _ (adicConfiguration_finite_separation 2 (by decide))

end ContinuousRectangleTilings

/-!
# Compact limits of stages with finite shift witnesses

The intersection of closed tails is a compact invariant set. Eventual
finite witnesses against each shift put that intersection in the free part.
A root legality test open in the product space then holds on every
sufficiently late stage if it holds on the intersection.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings





theorem subset_closedStageTail {A : Type*} [TopologicalSpace A] (U : ℕ → Set A)
    {N m : ℕ} (hNm : N ≤ m) : U m ⊆ closedStageTail U N := by
  intro x hx
  exact subset_closure (Set.mem_iUnion₂.mpr ⟨m, hNm, hx⟩)

theorem closedStageTail_antitone {A : Type*} [TopologicalSpace A] (U : ℕ → Set A) :
    Antitone (closedStageTail U) := by
  intro N M hNM
  apply closure_mono
  intro x hx
  obtain ⟨m, hMm, hxm⟩ := Set.mem_iUnion₂.mp hx
  exact Set.mem_iUnion₂.mpr ⟨m, hNM.trans hMm, hxm⟩

theorem isClosed_closedStageTail {A : Type*} [TopologicalSpace A] (U : ℕ → Set A) (N : ℕ) :
    IsClosed (closedStageTail U N) := isClosed_closure

theorem isCompact_stageTailCluster {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (U : ℕ → Set A) : IsCompact (stageTailCluster U) :=
  (isClosed_iInter fun N => isClosed_closedStageTail U N).isCompact

theorem stageTailCluster_nonempty {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (U : ℕ → Set A) (hU : ∀ m, (U m).Nonempty) : (stageTailCluster U).Nonempty := by
  apply IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (closedStageTail U)
  · intro N
    exact closedStageTail_antitone U (Nat.le_succ N)
  · intro N
    exact (hU N).mono (subset_closedStageTail U le_rfl)
  · exact (isClosed_closedStageTail U 0).isCompact
  · exact isClosed_closedStageTail U

theorem mapsTo_stageTailCluster {A : Type*} [TopologicalSpace A] (U : ℕ → Set A)
    {f : A → A} (hf : Continuous f) (hU : ∀ m, Set.MapsTo f (U m) (U m)) :
    Set.MapsTo f (stageTailCluster U) (stageTailCluster U) := by
  intro x hx
  apply Set.mem_iInter.mpr
  intro N
  have htail : Set.MapsTo f (⋃ m : ℕ, ⋃ _ : N ≤ m, U m) (⋃ m : ℕ, ⋃ _ : N ≤ m, U m) := by
    intro y hy
    obtain ⟨m, hm, hym⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨m, hm, hU m hym⟩
  exact htail.closure hf (Set.mem_iInter.mp hx N)

theorem mapsTo_shift_stageTailCluster {d : ℕ} (U : ℕ → Set (Site d → Bool))
    (hU : ∀ m g, Set.MapsTo (shift g) (U m) (U m)) (g : Site d) :
    Set.MapsTo (shift g) (stageTailCluster U) (stageTailCluster U) := by
  apply mapsTo_stageTailCluster U
  · exact continuous_pi (fun u => continuous_apply (u - g))
  · exact fun m => hU m g

/-- A finite disagreement test survives taking closures. If each nonzero
shift has such a test on an entire tail, the cluster consists of free points. -/
theorem stageTailCluster_subset_free_of_finite_separation {d : ℕ}
    (U : ℕ → Set (Site d → Bool))
    (hsep : ∀ g : Site d, g ≠ 0 → ∃ (W : Finset (Site d)) (N : ℕ),
      ∀ m ≥ N, ∀ x ∈ U m, ∃ w ∈ W, x (w - g) ≠ x w) :
    stageTailCluster U ⊆ {x | IsFree x} := by
  intro y hy g hg
  by_contra hne
  obtain ⟨W, N, hW⟩ := hsep g hne
  let test (w : Site d) : Set (Site d → Bool) := {z | z (w - g) ≠ z w}
  have hclosed (w : Site d) : IsClosed (test w) := by
    have hpair : Continuous (fun z : Site d → Bool => (z (w - g), z w)) :=
      (continuous_apply (w - g)).prodMk (continuous_apply w)
    exact (isClosed_discrete {uv : Bool × Bool | uv.1 ≠ uv.2}).preimage hpair
  have hsubset : (⋃ m : ℕ, ⋃ _ : N ≤ m, U m) ⊆ ⋃ w ∈ W, test w := by
    intro x hx
    obtain ⟨m, hm, hxm⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨w, hw, hdiff⟩ := hW m hm x hxm
    exact Set.mem_iUnion₂.mpr ⟨w, hw, hdiff⟩
  have htail : y ∈ closedStageTail U N := Set.mem_iInter.mp hy N
  have hyTest := closure_minimal hsubset (isClosed_biUnion_finset fun w _ => hclosed w) htail
  obtain ⟨w, _, hdiff⟩ := Set.mem_iUnion₂.mp hyTest
  exact hdiff (congrFun hg w)

/-- Every open neighborhood of the cluster contains a whole closed tail. -/
theorem exists_closedStageTail_subset_of_isOpen {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (U : ℕ → Set A) {V : Set A} (hV : IsOpen V) (hsub : stageTailCluster U ⊆ V) :
    ∃ N, closedStageTail U N ⊆ V := by
  classical
  by_contra h
  let bad (N : ℕ) := closedStageTail U N ∩ Vᶜ
  have hnonempty (N : ℕ) : (bad N).Nonempty := by
    by_contra hempty
    apply h
    refine ⟨N, ?_⟩
    intro x hx
    by_contra hxV
    exact hempty ⟨x, hx, hxV⟩
  have hclosed (N : ℕ) : IsClosed (bad N) :=
    (isClosed_closedStageTail U N).inter hV.isClosed_compl
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed bad
    (fun N y hy => ⟨closedStageTail_antitone U (Nat.le_succ N) hy.1, hy.2⟩)
    hnonempty (hclosed 0).isCompact hclosed
  have hxStages (N : ℕ) : x ∈ bad N := Set.mem_iInter.mp hx N
  exact (hxStages 0).2 (hsub (Set.mem_iInter.mpr fun N => (hxStages N).1))

theorem eventually_stage_subset_of_isOpen {A : Type*} [TopologicalSpace A] [CompactSpace A]
    (U : ℕ → Set A) {V : Set A} (hV : IsOpen V) (hsub : stageTailCluster U ⊆ V) :
    ∃ N, ∀ m ≥ N, U m ⊆ V := by
  obtain ⟨N, hN⟩ := exists_closedStageTail_subset_of_isOpen U hV hsub
  exact ⟨N, fun _ hm => (subset_closedStageTail U hm).trans hN⟩

/-- A sequence of nonempty invariant stages with eventual finite separation
has a nonempty compact free invariant cluster that controls open root tests. -/
theorem exists_compact_free_stageTailCluster {d : ℕ} (U : ℕ → Set (Site d → Bool))
    (hne : ∀ m, (U m).Nonempty)
    (hshift : ∀ m g, Set.MapsTo (shift g) (U m) (U m))
    (hsep : ∀ g : Site d, g ≠ 0 → ∃ (W : Finset (Site d)) (N : ℕ),
      ∀ m ≥ N, ∀ x ∈ U m, ∃ w ∈ W, x (w - g) ≠ x w) :
    ∃ K : Set (Site d → Bool), K.Nonempty ∧ IsCompact K ∧
      (∀ g, Set.MapsTo (shift g) K K) ∧ K ⊆ {x | IsFree x} ∧
      ∀ V : Set (Site d → Bool), IsOpen V → K ⊆ V → ∃ N, ∀ m ≥ N, U m ⊆ V := by
  exact ⟨stageTailCluster U, stageTailCluster_nonempty U hne, isCompact_stageTailCluster U,
    mapsTo_shift_stageTailCluster U hshift, stageTailCluster_subset_free_of_finite_separation U hsep,
    fun _ hV hsub => eventually_stage_subset_of_isOpen U hV hsub⟩

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- On a compact space of configurations, a continuous map into a discrete space
    is determined by a single finite set of input coordinates. -/
theorem exists_finite_coordinates_of_compact
    {I A B : Type*} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] {K : Set (I → A)}
    (hK : IsCompact K) (f : K → B) (hf : Continuous f) :
    ∃ W : Finset I, ∀ a b : K, (∀ i ∈ W, a.val i = b.val i) → f a = f b := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set (K × K) := {x | f x.1 ≠ f x.2}
  let U (i : I) : Set (K × K) := {x | x.1.val i ≠ x.2.val i}
  have hS : IsCompact S := by
    have hc : Continuous (fun x : K × K => (f x.1, f x.2)) :=
      (hf.comp continuous_fst).prodMk (hf.comp continuous_snd)
    exact ((isClosed_discrete {z : B × B | z.1 ≠ z.2}).preimage hc).isCompact
  have hU (i : I) : IsOpen (U i) := by
    have hcoord : Continuous (fun a : K => a.val i) :=
      (continuous_apply i).comp continuous_subtype_val
    have hc : Continuous (fun x : K × K => (x.1.val i, x.2.val i)) :=
      (hcoord.comp continuous_fst).prodMk (hcoord.comp continuous_snd)
    exact (isOpen_discrete {z : A × A | z.1 ≠ z.2}).preimage hc
  have hcover : S ⊆ ⋃ i, U i := by
    intro x hx
    by_contra hx'
    have hxeq : x.1 = x.2 := by
      apply Subtype.ext
      funext i
      by_contra h
      exact hx' (Set.mem_iUnion.mpr ⟨i, h⟩)
    exact hx (congrArg f hxeq)
  obtain ⟨W, hW⟩ := hS.elim_finite_subcover U hU hcover
  refine ⟨W, ?_⟩
  intro a b hcoords
  by_contra hfne
  obtain ⟨i, hi, hab⟩ := Set.mem_iUnion₂.mp (hW (show (a, b) ∈ S from hfne))
  exact hab (hcoords i hi)









end ContinuousRectangleTilings

/-!
# Finite-window tiling rules for sufficiently late stages

Extend the origin rule from the compact free cluster, then apply the
open legality test at the origin to all sufficiently late stages.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings



theorem latticeBlockCode_hasBlockWindowOn {d : ℕ} {A B : Type*} (W : Finset (Site d))
    (rule : (↥W → A) → B) (X : Set (Site d → A)) :
    HasBlockWindowOn (latticeBlockCode W rule) X W := by
  intro u x _ y _ h
  apply congrArg rule
  funext w
  exact h w.val w.property

theorem continuous_latticeBlockCode {d : ℕ} {A B : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B]
    (W : Finset (Site d)) (rule : (↥W → A) → B) : Continuous (latticeBlockCode W rule) := by
  apply continuous_pi
  intro u
  exact (continuous_of_discreteTopology (f := rule)).comp
    (continuous_pi fun w : ↥W => continuous_apply (u + w.val))

theorem latticeBlockCode_shift {d : ℕ} {A B : Type*} (W : Finset (Site d))
    (rule : (↥W → A) → B) (g : Site d) (x : Site d → A) :
    latticeBlockCode W rule (shift g x) = shift g (latticeBlockCode W rule x) := by
  funext u
  apply congrArg rule
  funext w
  change x (u + w.val - g) = x (u - g + w.val)
  exact congrArg x (by abel)



theorem isClopen_isTilingAtOrigin {d : ℕ} (P : Finset (Box d)) :
    IsClopen {x : Site d → TileLabel P | IsTilingAtOrigin x} := by
  letI : Finite (TileLabel P) := Finite.of_injective
    (fun l : TileLabel P => (⟨l.tile, l.offset⟩ : Σ R : ↥P, Offset R.val))
    (fun _ _ h => congrArg (fun p : Σ R : ↥P, Offset R.val => (⟨p.1, p.2⟩ : TileLabel P)) h)
  let tests (l : TileLabel P) : Set (Site d → TileLabel P) :=
    {x | x 0 = l} ∩ ⋂ v : Offset l.tile.val,
      {x | x (0 - offsetVector l.offset + offsetVector v) = ⟨l.tile, v⟩}
  have hset : {x : Site d → TileLabel P | IsTilingAtOrigin x} = ⋃ l, tests l := by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨x 0, rfl, Set.mem_iInter.mpr hx⟩
    · intro hx
      obtain ⟨l, hl, htest⟩ := Set.mem_iUnion.mp hx
      change IsTilingAtOrigin x
      unfold IsTilingAtOrigin
      change x 0 = l at hl
      rw [hl]
      exact Set.mem_iInter.mp htest
  rw [hset]
  apply isClopen_iUnion_of_finite
  intro l
  refine ((isClopen_discrete ({l} : Set (TileLabel P))).preimage (continuous_apply 0)).inter ?_
  apply isClopen_iInter_of_finite
  intro v
  exact (isClopen_discrete ({(⟨l.tile, v⟩ : TileLabel P)} : Set (TileLabel P))).preimage
    (continuous_apply (0 - offsetVector l.offset + offsetVector v))

theorem isTiling_iff_all_shifts_atOrigin {d : ℕ} {P : Finset (Box d)}
    (x : Site d → TileLabel P) : IsTiling x ↔ ∀ u : Site d, IsTilingAtOrigin (shift (-u) x) := by
  constructor
  · intro hx u
    exact (shiftTiling (-u) (⟨x, hx⟩ : TilingSpace P)).property 0
  · intro h u
    have hu := h u
    have hzero : shift (-u) x 0 = x u := by simp [shift]
    unfold IsTilingAtOrigin at hu
    rw [hzero] at hu
    intro v
    have hv := hu v
    change x (0 - offsetVector (x u).offset + offsetVector v - (-u)) = ⟨(x u).tile, v⟩ at hv
    rwa [show 0 - offsetVector (x u).offset + offsetVector v - (-u) =
      u - offsetVector (x u).offset + offsetVector v by abel] at hv

/-- An equivariant tiling restricted to a nonempty compact invariant free set
agrees there with a finite-window rule on the full binary shift. -/
theorem exists_latticeBlockCode_agrees_on_compact_free {d : ℕ} {P : Finset (Box d)}
    (K : Set (Site d → Bool)) (hne : K.Nonempty) (hcompact : IsCompact K)
    (hshift : ∀ g, Set.MapsTo (shift g) K K) (hfree : K ⊆ {x | IsFree x})
    (f : FreeBinaryShift d → TilingSpace P) (hf : Continuous f)
    (hequiv : ∀ (g : Site d) (x : FreeBinaryShift d), f (shiftFree g x) = shiftTiling g (f x)) :
    ∃ (W : Finset (Site d)) (rule : (↥W → Bool) → TileLabel P), ∀ x : K,
      latticeBlockCode W rule x.val = (f ⟨x.val, hfree x.property⟩).val := by
  classical
  let incl (x : K) : FreeBinaryShift d := ⟨x.val, hfree x.property⟩
  let root (x : K) : TileLabel P := (f (incl x)).val 0
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  have hroot : Continuous root :=
    (continuous_apply 0).comp (continuous_subtype_val.comp (hf.comp hincl))
  obtain ⟨W, hW⟩ := exists_finite_coordinates_of_compact hcompact root hroot
  obtain ⟨x₀, hx₀⟩ := hne
  let rule (p : ↥W → Bool) : TileLabel P :=
    if h : ∃ z : K, (fun w : ↥W => z.val w.val) = p then root h.choose else root ⟨x₀, hx₀⟩
  have hrule (x : K) : rule (fun w => x.val w.val) = root x := by
    have h : ∃ z : K, (fun w : ↥W => z.val w.val) = fun w => x.val w.val := ⟨x, rfl⟩
    simp only [rule, dif_pos h]
    apply hW
    intro w hw
    exact congrFun h.choose_spec ⟨w, hw⟩
  refine ⟨W, rule, ?_⟩
  intro x
  funext u
  let atU : K := ⟨shift (-u) x.val, hshift (-u) x.property⟩
  have hmatch : (fun w : ↥W => x.val (u + w.val)) = fun w : ↥W => atU.val w.val := by
    funext w
    change x.val (u + w.val) = x.val (w.val - (-u))
    exact congrArg x.val (by abel)
  have hshiftIncl : incl atU = shiftFree (-u) (incl x) := Subtype.ext rfl
  change rule (fun w : ↥W => x.val (u + w.val)) = (f (incl x)).val u
  rw [hmatch, hrule]
  change (f (incl atU)).val 0 = (f (incl x)).val u
  rw [hshiftIncl, hequiv]
  change shift (-u) (f (incl x)).val 0 = (f (incl x)).val u
  simp [shift]

/-- One finite-window rule produces legal tilings on all sufficiently late
invariant stages with eventual finite shift witnesses. -/
theorem exists_latticeBlockCode_eventually_tiling {d : ℕ} {P : Finset (Box d)}
    (htiling : HasContinuousTiling P) (U : ℕ → Set (Site d → Bool))
    (hne : ∀ m, (U m).Nonempty)
    (hshift : ∀ m g, Set.MapsTo (shift g) (U m) (U m))
    (hsep : ∀ g : Site d, g ≠ 0 → ∃ (W : Finset (Site d)) (N : ℕ),
      ∀ m ≥ N, ∀ x ∈ U m, ∃ w ∈ W, x (w - g) ≠ x w) :
    ∃ (W : Finset (Site d)) (rule : (↥W → Bool) → TileLabel P) (N : ℕ),
      ∀ m ≥ N, ∀ x ∈ U m, IsTiling (latticeBlockCode W rule x) := by
  obtain ⟨f, hf, hequiv⟩ := htiling
  obtain ⟨K, hKne, hKcompact, hKshift, hKfree, hlate⟩ :=
    exists_compact_free_stageTailCluster U hne hshift hsep
  obtain ⟨W, rule, hagree⟩ :=
    exists_latticeBlockCode_agrees_on_compact_free K hKne hKcompact hKshift hKfree f hf hequiv
  let test : Set (Site d → Bool) := latticeBlockCode W rule ⁻¹' {y | IsTilingAtOrigin y}
  have hopen : IsOpen test :=
    (isClopen_isTilingAtOrigin P).isOpen.preimage (continuous_latticeBlockCode W rule)
  have hKtest : K ⊆ test := by
    intro x hx
    change IsTilingAtOrigin (latticeBlockCode W rule x)
    rw [hagree ⟨x, hx⟩]
    exact (f ⟨x, hKfree hx⟩).property 0
  obtain ⟨N, hN⟩ := hlate test hopen hKtest
  refine ⟨W, rule, N, ?_⟩
  intro m hm x hx
  apply (isTiling_iff_all_shifts_atOrigin _).mpr
  intro u
  rw [← latticeBlockCode_shift W rule (-u) x]
  exact hN m hm (hshift m (-u) hx)



end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- A continuous tiling yields a strongly irreducible tiling subshift that
contains a point of each sufficiently large common lattice period. -/
theorem HasContinuousTiling.exists_stronglyIrreducible_periodic_subshift
    {d : ℕ} {P : Finset (Box d)} (h : HasContinuousTiling P) :
    ∃ N : ℕ, ∃ X : Set (Site d → TileLabel P), X.Nonempty ∧ IsClosed X ∧
      (∀ g, Set.MapsTo (shift g) X X) ∧ StronglyIrreducible X ∧
      X ⊆ {x | IsTiling x} ∧
      ∀ m ≥ N, ∃ x ∈ X, ∀ g : Site d, torusQuotient d m g = 0 → shift g x = x := by
  let seed := adicConfiguration (d := d) 2 (by decide)
  let U := paintingStage seed
  obtain ⟨W, rule, N, hlegal⟩ := exists_latticeBlockCode_eventually_tiling h U
    (paintingStage_nonempty seed) (paintingStage_shift seed) adicPaintingStage_eventual_finite_separation
  let F := latticeBlockCode W rule
  let X := F '' U N
  have hcompact : IsCompact X := (paintingStage_isCompact seed N).image
    (continuous_latticeBlockCode W rule)
  have hSI : StronglyIrreducible X := (paintingStage_stronglyIrreducible seed N).image_of_hasBlockWindowOn
    (latticeBlockCode_hasBlockWindowOn W rule (U N))
  refine ⟨2 * N + 1, X, (paintingStage_nonempty seed N).image F, hcompact.isClosed,
    ?_, hSI, ?_, ?_⟩
  · rintro g _ ⟨x, hx, rfl⟩
    exact ⟨shift g x, paintingStage_shift seed N g hx, latticeBlockCode_shift W rule g x⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hlegal N le_rfl x hx
  · intro m hm
    obtain ⟨x, hx, hper⟩ := paintingStage_has_periodic d N m seed (by omega)
    refine ⟨F x, ⟨x, hx, rfl⟩, ?_⟩
    intro g hg
    have he := latticeBlockCode_shift W rule g x
    rw [hper g hg] at he
    exact he.symm

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings

variable {G : Type*} [Group G]





private theorem lineProduct_step (edge : ℤ → G) (n : ℤ) :
    lineProduct edge (n + 1) = lineProduct edge n * edge n := by
  by_cases hn : 0 ≤ n
  · exact Int.inductionOn'_add_one hn
  · have h : n + 1 ≤ 0 := by omega
    have hb : lineProduct edge (n + 1 - 1) =
        lineProduct edge (n + 1) * (edge (n + 1 - 1))⁻¹ :=
      Int.inductionOn'_sub_one h
    rw [show n + 1 - 1 = n by omega] at hb
    rw [hb]
    group

private theorem lineRecurrence_unique {edge F F' : ℤ → G}
    (h0 : F 0 = F' 0)
    (hF : ∀ n, F (n + 1) = F n * edge n)
    (hF' : ∀ n, F' (n + 1) = F' n * edge n) :
    ∀ n, F n = F' n := by
  intro n
  induction n using Int.induction_on with
  | zero => exact h0
  | succ n ih => rw [hF, hF', ih]
  | pred n ih =>
    apply mul_right_cancel (b := edge (-(n : ℤ) - 1))
    rw [← hF, ← hF', show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega]
    exact ih



namespace FlatGridEdges

variable (E : FlatGridEdges G)

private theorem rowProduct_vertical (i j : ℤ) :
    lineProduct (fun k => E.horizontal k j) i * E.vertical i j =
      E.vertical 0 j * lineProduct (fun k => E.horizontal k (j + 1)) i := by
  apply lineRecurrence_unique (edge := fun k => E.horizontal k (j + 1)) _ _ _ i
  · simp
  · intro n
    rw [lineProduct_step, mul_assoc, E.square, ← mul_assoc]
  · intro n
    rw [lineProduct_step, mul_assoc]





theorem potential_step_horizontal (i j : ℤ) :
    E.potential (i + 1) j = E.potential i j * E.horizontal i j := by
  simp only [potential, lineProduct_step, mul_assoc]

theorem potential_step_vertical (i j : ℤ) :
    E.potential i (j + 1) = E.potential i j * E.vertical i j := by
  rw [potential, lineProduct_step, mul_assoc, ← E.rowProduct_vertical, ← mul_assoc]
  rfl

private theorem gridRecurrence_unique {F F' : ℤ → ℤ → G}
    (h0 : F 0 0 = F' 0 0)
    (hFH : ∀ i j, F (i + 1) j = F i j * E.horizontal i j)
    (hFV : ∀ i j, F i (j + 1) = F i j * E.vertical i j)
    (hFH' : ∀ i j, F' (i + 1) j = F' i j * E.horizontal i j)
    (hFV' : ∀ i j, F' i (j + 1) = F' i j * E.vertical i j)
    (i j : ℤ) : F i j = F' i j := by
  have hcol := lineRecurrence_unique h0 (hFV 0) (hFV' 0) j
  exact lineRecurrence_unique (edge := fun k => E.horizontal k j)
    (F := fun k => F k j) (F' := fun k => F' k j)
    hcol (fun k => hFH k j) (fun k => hFH' k j) i



/-- Integration adds along translated paths. This is the group cocycle identity. -/
theorem potential_add (a b i j : ℤ) :
    E.potential (a + i) (b + j) =
      E.potential a b * (E.translated a b).potential i j := by
  apply (E.translated a b).gridRecurrence_unique
    (F := fun i j => E.potential (a + i) (b + j))
    (F' := fun i j => E.potential a b * (E.translated a b).potential i j) _ _ _ _ _ i j
  · simp
  · intro i j
    simpa [translated, add_assoc] using E.potential_step_horizontal (a + i) (b + j)
  · intro i j
    simpa [translated, add_assoc] using E.potential_step_vertical (a + i) (b + j)
  · intro i j
    change E.potential a b * (E.translated a b).potential (i + 1) j =
      E.potential a b * (E.translated a b).potential i j * (E.translated a b).horizontal i j
    rw [potential_step_horizontal, mul_assoc]
  · intro i j
    change E.potential a b * (E.translated a b).potential i (j + 1) =
      E.potential a b * (E.translated a b).potential i j * (E.translated a b).vertical i j
    rw [potential_step_vertical, mul_assoc]



theorem potential_map {H : Type*} [Group H] (f : G →* H) (i j : ℤ) :
    (E.map f).potential i j = f (E.potential i j) := by
  apply (E.map f).gridRecurrence_unique
    (F := (E.map f).potential)
    (F' := fun i j => f (E.potential i j)) _ _ _ _ _ i j
  · simp
  · exact (E.map f).potential_step_horizontal
  · exact (E.map f).potential_step_vertical
  · intro i j
    dsimp [map]
    rw [potential_step_horizontal, map_mul]
  · intro i j
    dsimp [map]
    rw [potential_step_vertical, map_mul]

/-- For constant horizontal and vertical labels, integration gives the
    corresponding powers along the two coordinate axes. -/
theorem potential_of_constant (a b : G)
    (hH : ∀ i j, E.horizontal i j = a) (hV : ∀ i j, E.vertical i j = b)
    (i j : ℤ) : E.potential i j = b ^ j * a ^ i := by
  have hcomm : Commute a b := by
    simpa [hH, hV] using E.square 0 0
  apply E.gridRecurrence_unique
    (F := E.potential) (F' := fun i j => b ^ j * a ^ i) _ _ _ _ _ i j
  · simp
  · exact E.potential_step_horizontal
  · exact E.potential_step_vertical
  · intro i j
    change b ^ j * a ^ (i + 1) = b ^ j * a ^ i * E.horizontal i j
    rw [hH, zpow_add_one, mul_assoc]
  · intro i j
    change b ^ (j + 1) * a ^ i = b ^ j * a ^ i * E.vertical i j
    rw [hV, zpow_add_one, mul_assoc, ← (hcomm.zpow_left i).eq, ← mul_assoc]

end FlatGridEdges

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings.BarCocycle

open BarFreeProduct









/-- The planar bar cocycle has the expected two residues for the displacement. -/
theorem residues_barPotential {p q : ℕ+} (x : TilingSpace (palette p q)) (i j : ℤ) :
    residues ((barGridEdges x).potential i j) =
      (Multiplicative.ofAdd (i : ZMod (p : ℕ)), Multiplicative.ofAdd (j : ZMod (q : ℕ))) := by
  let C := (barGridEdges x).map residues
  have hh (a b : ℤ) : C.horizontal a b = (Multiplicative.ofAdd 1, 1) := by
    simp [C, FlatGridEdges.map, barGridEdges, horizontalEdge]
  have hv (a b : ℤ) : C.vertical a b = (1, Multiplicative.ofAdd 1) := by
    simp [C, FlatGridEdges.map, barGridEdges, verticalEdge]
  rw [← (barGridEdges x).potential_map residues]
  change C.potential i j = _
  rw [C.potential_of_constant _ _ hh hv]
  ext <;> simp [← ofAdd_zsmul, zsmul_eq_mul]

private theorem gridSite_add (a b i j : ℤ) :
    gridSite (a + i) (b + j) = gridSite a b + gridSite i j := by
  funext k
  fin_cases k <;> simp [gridSite]

private theorem barGridEdges_shift {p q : ℕ+} (x : TilingSpace (palette p q)) (a b : ℤ) :
    barGridEdges (shiftTiling (-gridSite a b) x) = (barGridEdges x).translated a b := by
  let h : BarFreeProduct (p : ℕ) (q : ℕ) := horizontalGenerator
  let v : BarFreeProduct (p : ℕ) (q : ℕ) := verticalGenerator
  ext i j
  · change horizontalEdge h v (shift (-gridSite a b) x.val) (gridSite i j) =
      horizontalEdge h v x.val (gridSite (a + i) (b + j))
    rw [gridSite_add, add_comm (gridSite a b)]
    simp [horizontalEdge, shift]
  · change verticalEdge h v (shift (-gridSite a b) x.val) (gridSite i j) =
      verticalEdge h v x.val (gridSite (a + i) (b + j))
    rw [gridSite_add, add_comm (gridSite a b)]
    simp [verticalEdge, shift]

theorem barPotential_add {p q : ℕ+} (x : TilingSpace (palette p q)) (a b i j : ℤ) :
    (barGridEdges x).potential (a + i) (b + j) =
      (barGridEdges x).potential a b *
        (barGridEdges (shiftTiling (-(![a, b] : Site 2)) x)).potential i j := by
  change _ = (barGridEdges x).potential a b *
    (barGridEdges (shiftTiling (-gridSite a b) x)).potential i j
  rw [barGridEdges_shift]
  exact (barGridEdges x).potential_add a b i j

end ContinuousRectangleTilings.BarCocycle

/-!
# Reduced-word lengths for the actual bar free product

The primary group remains `BarFreeProduct p q`, Mathlib's binary coproduct.
An explicit multiplicative equivalence transfers Mathlib's indexed-coproduct
normal form. In particular, the length below counts nonidentity syllables,
not generators in a presentation or unreduced expressions.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ReducedWords

open Monoid.CoprodI

universe u v

section IndexedLength

variable {ι : Type u} {M : ι → Type v} [∀ i, Monoid (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)]











/-- Multiplication by one free-factor element adds at most one syllable. -/
theorem length_of_smul_le {i : ι} (a : M i) (w : Word M) :
    (Monoid.CoprodI.of a • w).toList.length ≤ w.toList.length + 1 := by
  let p := Word.equivPair i w
  have hp : Word.rcons p = w := Word.equivPair i |>.symm_apply_apply w
  have htail : p.tail.toList.length ≤ w.toList.length := by
    rw [← hp]
    unfold Word.rcons
    split_ifs <;> simp [Word.cons]
  have hnew : (Monoid.CoprodI.of a • w).toList.length ≤ p.tail.toList.length + 1 := by
    rw [Word.of_smul_def]
    unfold Word.rcons
    split_ifs <;> simp [Word.cons, p]
  omega

theorem length_prod_smul_le (a b : Word M) :
    (a.prod • b).toList.length ≤ a.toList.length + b.toList.length := by
  induction a using Word.consRecOn with
  | empty => simp
  | cons i a w hfirst hne ih =>
    rw [Word.prod_cons, mul_smul]
    have h := length_of_smul_le a (w.prod • b)
    simp only [Word.cons_toList, List.length_cons]
    omega

/-- The reduced-word syllable length satisfies the triangle inequality. -/
theorem indexedLength_mul (g h : Monoid.CoprodI M) :
    indexedLength (g * h) ≤ indexedLength g + indexedLength h := by
  have hbound := length_prod_smul_le (Word.equiv g) (Word.equiv h)
  rw [prod_word_equiv] at hbound
  change ((g * h) • (Word.empty : Word M)).toList.length ≤ _
  rw [mul_smul]
  exact hbound

/-- An arbitrary power in one factor still has at most one syllable. -/
theorem indexedLength_of_le {i : ι} (a : M i) :
    indexedLength (Monoid.CoprodI.of a) ≤ 1 := by
  simpa only [indexedLength, Word.equiv, Equiv.coe_fn_mk, Word.empty_toList,
    List.length_nil, zero_add] using length_of_smul_le a (Word.empty : Word M)











/-- Powers of a non-factor cyclically reduced word have exactly linear
syllable length. This is the power-growth identity used for the bar obstruction. -/
theorem indexedLength_cyclic_pow {i j : ι} (w : NeWord M i j) (hij : i ≠ j) (n : ℕ) :
    indexedLength (w.prod ^ n) = n * w.toList.length := by
  cases n with
  | zero => simp
  | succ n =>
    rw [← cyclicRepeat_prod w hij n, indexedLength_neWord_prod, cyclicRepeat_length]

end IndexedLength

section IndexedGroup

variable {ι : Type u} {M : ι → Type v} [∀ i, Group (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)]





theorem indexedLength_conjugate_le (a g : Monoid.CoprodI M) :
    indexedLength (a * g * a⁻¹) ≤ indexedLength g + 2 * indexedLength a := by
  have h₁ := indexedLength_mul a g
  have h₂ := indexedLength_mul (a * g) a⁻¹
  rw [indexedLength_inv] at h₂
  omega

theorem indexedLength_le_conjugate (a g : Monoid.CoprodI M) :
    indexedLength g ≤ indexedLength (a * g * a⁻¹) + 2 * indexedLength a := by
  have h := indexedLength_conjugate_le a⁻¹ (a * g * a⁻¹)
  rw [inv_inv, indexedLength_inv] at h
  have heq : a⁻¹ * (a * g * a⁻¹) * a = g := by group
  rwa [heq] at h

end IndexedGroup

section BinaryEquivalence

variable (A B : Type u) [Group A] [Group B]













variable [DecidableEq A] [DecidableEq B]







theorem length_mul (g h : Monoid.Coprod A B) : length A B (g * h) ≤ length A B g + length A B h := by
  simpa only [length, map_mul] using indexedLength_mul (binaryIndexedEquiv A B g) (binaryIndexedEquiv A B h)

theorem length_inl_le (a : A) : length A B (Monoid.Coprod.inl a) ≤ 1 := by
  change indexedLength (binaryToIndexed A B (Monoid.Coprod.inl a)) ≤ 1
  rw [binaryToIndexed, Monoid.Coprod.lift_apply_inl]
  exact indexedLength_of_le (M := Factor A B) (i := false) a

theorem length_inr_le (b : B) : length A B (Monoid.Coprod.inr b) ≤ 1 := by
  change indexedLength (binaryToIndexed A B (Monoid.Coprod.inr b)) ≤ 1
  rw [binaryToIndexed, Monoid.Coprod.lift_apply_inr]
  exact indexedLength_of_le (M := Factor A B) (i := true) b



theorem length_pow_le (g : Monoid.Coprod A B) (n : ℕ) :
    length A B (g ^ n) ≤ n * length A B g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have h := length_mul A B (g ^ n) g
    rw [Nat.succ_mul]
    omega



theorem length_le_conjugate (a g : Monoid.Coprod A B) :
    length A B g ≤ length A B (a * g * a⁻¹) + 2 * length A B a := by
  simpa only [length, map_mul, map_inv] using
    indexedLength_le_conjugate (binaryIndexedEquiv A B a) (binaryIndexedEquiv A B g)

theorem length_conjugate_le (a g : Monoid.Coprod A B) :
    length A B (a * g * a⁻¹) ≤ length A B g + 2 * length A B a := by
  simpa only [length, map_mul, map_inv] using
    indexedLength_conjugate_le (binaryIndexedEquiv A B a) (binaryIndexedEquiv A B g)

theorem length_cyclic_pow {i j : Bool} (w : NeWord (Factor A B) i j) (hij : i ≠ j) (n : ℕ) :
    length A B ((binaryIndexedEquiv A B).symm w.prod ^ n) = n * w.toList.length := by
  simpa only [length, map_pow, MulEquiv.apply_symm_apply] using indexedLength_cyclic_pow w hij n

/-- A fixed conjugator changes the power-growth formula by a uniform additive bound. -/
theorem length_conjugate_cyclic_pow {i j : Bool} (w : NeWord (Factor A B) i j)
    (hij : i ≠ j) (a : Monoid.Coprod A B) (n : ℕ) :
    n * w.toList.length ≤
      length A B ((a * (binaryIndexedEquiv A B).symm w.prod * a⁻¹) ^ n) +
        2 * length A B a ∧
    length A B ((a * (binaryIndexedEquiv A B).symm w.prod * a⁻¹) ^ n) ≤
      n * w.toList.length + 2 * length A B a := by
  rw [conj_pow]
  constructor
  · simpa only [length_cyclic_pow A B w hij n] using
      length_le_conjugate A B a ((binaryIndexedEquiv A B).symm w.prod ^ n)
  · simpa only [length_cyclic_pow A B w hij n] using
      length_conjugate_le A B a ((binaryIndexedEquiv A B).symm w.prod ^ n)

end BinaryEquivalence
end ContinuousRectangleTilings.ReducedWords

namespace ContinuousRectangleTilings.BarFreeProduct







theorem syllableLength_mul {p q : ℕ} (g h : BarFreeProduct p q) :
    syllableLength (g * h) ≤ syllableLength g + syllableLength h :=
  ReducedWords.length_mul _ _ g h





theorem syllableLength_le_conjugate {p q : ℕ} (a g : BarFreeProduct p q) :
    syllableLength g ≤ syllableLength (a * g * a⁻¹) + 2 * syllableLength a :=
  ReducedWords.length_le_conjugate _ _ a g

theorem syllableLength_horizontal_pow_le {p q : ℕ} (n : ℕ) :
    syllableLength ((horizontalGenerator : BarFreeProduct p q) ^ n) ≤ 1 := by
  change ReducedWords.length _ _ ((Monoid.Coprod.inl (Multiplicative.ofAdd (1 : ZMod p))) ^ n) ≤ 1
  rw [← map_pow]
  exact ReducedWords.length_inl_le _ _ _

theorem syllableLength_vertical_pow_le {p q : ℕ} (n : ℕ) :
    syllableLength ((verticalGenerator : BarFreeProduct p q) ^ n) ≤ 1 := by
  change ReducedWords.length _ _ ((Monoid.Coprod.inr (Multiplicative.ofAdd (1 : ZMod q))) ^ n) ≤ 1
  rw [← map_pow]
  exact ReducedWords.length_inr_le _ _ _

end ContinuousRectangleTilings.BarFreeProduct

/-!
# Cyclic reduction in the actual free product

Matching endpoint factors can be rotated together, strictly shortening the
normal form. Finite descent therefore gives an identity, a factor element,
or a nonempty reduced word with different endpoint factors.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings.ReducedWords

open Monoid.CoprodI

universe u v

section Indexed

variable {ι : Type u} {M : ι → Type v} [∀ i, Group (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)]

/-- Multiplication in the first factor can only replace or delete the first
syllable; it cannot create an additional syllable. -/
theorem indexedLength_of_mul_neWord_le {i j : ι} (w : NeWord M i j) (a : M i) :
    indexedLength (Monoid.CoprodI.of a * w.prod) ≤ w.toList.length := by
  induction w with
  | singleton b hb =>
    simpa only [NeWord.prod_singleton, ← map_mul, NeWord.toList,
      List.length_singleton] using indexedLength_of_le (a * b)
  | append w₁ hne w₂ ih₁ ih₂ =>
    rw [NeWord.append_prod, ← mul_assoc]
    have h := indexedLength_mul (Monoid.CoprodI.of a * w₁.prod) w₂.prod
    rw [indexedLength_neWord_prod] at h
    simpa only [NeWord.toList, List.length_append] using le_trans h (Nat.add_le_add_right (ih₁ a) _)

/-- The analogous no-growth estimate for the final factor. -/
theorem indexedLength_neWord_mul_of_le {i j : ι} (w : NeWord M i j) (a : M j) :
    indexedLength (w.prod * Monoid.CoprodI.of a) ≤ w.toList.length := by
  have h := indexedLength_of_mul_neWord_le w.inv a⁻¹
  rw [NeWord.inv_prod, map_inv, ← mul_inv_rev, indexedLength_inv,
    neWord_inv_length] at h
  exact h

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem word_empty_or_cons (w : Word M) :
    w = Word.empty ∨ ∃ (i : ι) (a : M i) (tail : Word M)
      (hfirst : tail.fstIdx ≠ some i) (ha : a ≠ 1), w = Word.cons a tail hfirst ha := by
  induction w using Word.consRecOn with
  | empty => exact Or.inl rfl
  | cons i a tail hfirst ha _ => exact Or.inr ⟨i, a, tail, hfirst, ha, rfl⟩



/-- Every free-product element is conjugate to a cyclic core. -/
theorem exists_indexed_cyclic_reduction (g : Monoid.CoprodI M) :
    ∃ a c : Monoid.CoprodI M, g = a * c * a⁻¹ ∧ IsIndexedCyclicCore c := by
  suffices ∀ n : ℕ, ∀ g : Monoid.CoprodI M, indexedLength g = n →
      ∃ a c : Monoid.CoprodI M, g = a * c * a⁻¹ ∧ IsIndexedCyclicCore c from this _ g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro g hn
    rcases word_empty_or_cons (Word.equiv g) with hw | ⟨i, b, tail, hfirst, hb, hw⟩
    · have hg : g = 1 := by
        have hp := congrArg Word.prod hw
        simpa only [prod_word_equiv, Word.prod_empty] using hp
      exact ⟨1, g, by simp, Or.inl hg⟩
    · have hg : g = Monoid.CoprodI.of b * tail.prod := by
        rw [← prod_word_equiv g, hw, Word.prod_cons]
      by_cases ht : tail = Word.empty
      · refine ⟨1, g, by simp, Or.inr (Or.inl ⟨i, b, ?_⟩)⟩
        simpa only [ht, Word.prod_empty, mul_one] using hg
      · obtain ⟨k, j, w, htail⟩ := NeWord.of_word tail ht
        have hik : i ≠ k := by
          intro hik
          subst k
          apply hfirst
          rw [← htail]
          simp only [Word.fstIdx, NeWord.toWord, NeWord.toList_head?, Option.map_some]
        have hgw : g = Monoid.CoprodI.of b * w.prod := by
          rw [hg, ← htail]
          rfl
        by_cases hij : i = j
        · subst j
          have hshort : indexedLength (w.prod * Monoid.CoprodI.of b) < n := by
            have hbound := indexedLength_neWord_mul_of_le w b
            have hlen : indexedLength g = w.toList.length + 1 := by
              rw [indexedLength, hw, Word.cons_toList, List.length_cons, ← htail]
              rfl
            omega
          obtain ⟨a, c, hac, hc⟩ := ih _ hshort (w.prod * Monoid.CoprodI.of b) rfl
          refine ⟨Monoid.CoprodI.of b * a, c, ?_, hc⟩
          rw [hgw]
          calc
            Monoid.CoprodI.of b * w.prod =
                Monoid.CoprodI.of b * (w.prod * Monoid.CoprodI.of b) *
                  (Monoid.CoprodI.of b)⁻¹ := by group
            _ = Monoid.CoprodI.of b * (a * c * a⁻¹) * (Monoid.CoprodI.of b)⁻¹ := by rw [hac]
            _ = (Monoid.CoprodI.of b * a) * c * (Monoid.CoprodI.of b * a)⁻¹ := by group
        · refine ⟨1, g, by simp, Or.inr (Or.inr
            ⟨i, j, NeWord.append (NeWord.singleton b hb) hik w, hij, ?_⟩)⟩
          simpa only [NeWord.append_prod, NeWord.prod_singleton] using hgw

end Indexed

section WordSizes

variable {ι : Type u} {M : ι → Type v} [∀ i, Monoid (M i)]

theorem neWord_length_pos {i j : ι} (w : NeWord M i j) : 0 < w.toList.length :=
  Nat.pos_of_ne_zero (fun h => w.toList_ne_nil (List.length_eq_zero_iff.mp h))

theorem neWord_head_ne_one {i j : ι} (w : NeWord M i j) : w.head ≠ 1 := by
  induction w with
  | singleton a ha => exact ha
  | append w₁ _ _ ih₁ _ => exact ih₁

theorem neWord_length_one {i j : ι} (w : NeWord M i j) (h : w.toList.length = 1) :
    i = j ∧ w.prod = Monoid.CoprodI.of w.head := by
  cases w with
  | singleton a ha => exact ⟨rfl, NeWord.prod_singleton a ha⟩
  | append w₁ hne w₂ =>
    have h₁ := neWord_length_pos w₁
    have h₂ := neWord_length_pos w₂
    simp only [NeWord.toList, List.length_append] at h
    omega

end WordSizes

section Binary

variable (A B : Type u) [Group A] [Group B]











variable [DecidableEq A] [DecidableEq B]

/-- Every element of the primary group is conjugate to an identity,
a single-factor element, or a distinct-endpoint reduced word. -/
theorem exists_cyclic_reduction (g : Monoid.Coprod A B) :
    ∃ a c : Monoid.Coprod A B, g = a * c * a⁻¹ ∧ IsCyclicCore A B c := by
  obtain ⟨a, c, hconj, hc⟩ := exists_indexed_cyclic_reduction (binaryIndexedEquiv A B g)
  refine ⟨(binaryIndexedEquiv A B).symm a, (binaryIndexedEquiv A B).symm c, ?_, ?_⟩
  · have h := congrArg (binaryIndexedEquiv A B).symm hconj
    simpa only [MulEquiv.symm_apply_apply, map_mul, map_inv] using h
  · rcases hc with rfl | ⟨i, x, rfl⟩ | ⟨i, j, w, hij, rfl⟩
    · exact Or.inl (map_one _)
    · cases i with
      | false => exact Or.inr (Or.inl ⟨x, binaryIndexedEquiv_symm_of_false A B x⟩)
      | true => exact Or.inr (Or.inr (Or.inl ⟨x, binaryIndexedEquiv_symm_of_true A B x⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨i, j, w, hij, rfl⟩))

end Binary

section Projection

variable (A B : Type u) [Group A] [Group B]







theorem rightProjection_eq_snd_toProd (g : Monoid.Coprod A B) :
    rightProjection A B g = (Monoid.Coprod.toProd g).2 := by
  have h : rightProjection A B = (MonoidHom.snd A B).comp Monoid.Coprod.toProd := by
    apply Monoid.Coprod.hom_ext <;> ext x <;> rfl
  exact DFunLike.congr_fun h g

/-- A two-syllable cyclic word has nontrivial projection to the second factor. -/
theorem rightProjection_ne_one_of_cyclic_length_two {i j : Bool}
    (w : NeWord (Factor A B) i j) (hij : i ≠ j) (hlen : w.toList.length = 2) :
    rightProjection A B ((binaryIndexedEquiv A B).symm w.prod) ≠ 1 := by
  cases w with
  | singleton a ha => exact False.elim (hij rfl)
  | @append i k l j w₁ hkl w₂ =>
    have hp₁ := neWord_length_pos w₁
    have hp₂ := neWord_length_pos w₂
    simp only [NeWord.toList, List.length_append] at hlen
    have h₁ : w₁.toList.length = 1 := by omega
    have h₂ : w₂.toList.length = 1 := by omega
    obtain ⟨rfl, hw₁⟩ := neWord_length_one w₁ h₁
    obtain ⟨rfl, hw₂⟩ := neWord_length_one w₂ h₂
    rw [NeWord.append_prod, hw₁, hw₂, map_mul, map_mul]
    cases i <;> cases l
    · exact False.elim (hij rfl)
    · simpa only [binaryIndexedEquiv_symm_of_false, binaryIndexedEquiv_symm_of_true,
        rightProjection_inl, rightProjection_inr, one_mul] using neWord_head_ne_one w₂
    · simpa only [binaryIndexedEquiv_symm_of_false, binaryIndexedEquiv_symm_of_true,
        rightProjection_inl, rightProjection_inr, mul_one] using neWord_head_ne_one w₁
    · exact False.elim (hij rfl)

theorem cyclic_length_ge_three_of_rightProjection_eq_one {i j : Bool}
    (w : NeWord (Factor A B) i j) (hij : i ≠ j)
    (hp : rightProjection A B ((binaryIndexedEquiv A B).symm w.prod) = 1) :
    3 ≤ w.toList.length := by
  have hpos := neWord_length_pos w
  have hne₁ : w.toList.length ≠ 1 := fun h => hij (neWord_length_one w h).1
  have hne₂ : w.toList.length ≠ 2 := fun h =>
    rightProjection_ne_one_of_cyclic_length_two A B w hij h hp
  omega

end Projection

section CommutativeProjection

variable (A B : Type u) [Group A] [CommGroup B]



variable [DecidableEq A] [DecidableEq B]

/-- A cyclic core whose opposite cyclic projection vanishes has power
growth at least three, up to the fixed conjugator's additive error. -/
theorem three_mul_le_length_conjugate_cyclic_pow {i j : Bool}
    (w : NeWord (Factor A B) i j) (hij : i ≠ j) (a : Monoid.Coprod A B)
    (hp : rightProjection A B (a * (binaryIndexedEquiv A B).symm w.prod * a⁻¹) = 1)
    (n : ℕ) :
    3 * n ≤ length A B ((a * (binaryIndexedEquiv A B).symm w.prod * a⁻¹) ^ n) +
      2 * length A B a := by
  have hlen := cyclic_length_ge_three_of_rightProjection_eq_one A B w hij
    (by simpa only [rightProjection_conjugate] using hp)
  have hbound := (length_conjugate_cyclic_pow A B w hij a n).1
  nlinarith

/-- An element with trivial second projection and a slope-two power bound
must be conjugate into the first factor. The cyclic-word alternative would
have slope at least three, contradicting the bound at a concrete exponent. -/
theorem conjugate_inl_of_rightProjection_eq_one_of_power_bound (g : Monoid.Coprod A B)
    (hp : rightProjection A B g = 1) (C : ℕ)
    (hupper : ∀ n : ℕ, length A B (g ^ n) ≤ 2 * n + C) :
    ∃ (a : Monoid.Coprod A B) (x : A), g = a * Monoid.Coprod.inl x * a⁻¹ := by
  obtain ⟨a, c, hconj, hc⟩ := exists_cyclic_reduction A B g
  rcases hc with rfl | ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨i, j, w, hij, rfl⟩
  · exact ⟨a, 1, by simpa only [map_one] using hconj⟩
  · exact ⟨a, x, hconj⟩
  · have hy : y = 1 := by
      rw [hconj, rightProjection_conjugate, rightProjection_inr] at hp
      exact hp
    subst y
    exact ⟨a, 1, by simpa only [map_one] using hconj⟩
  · rw [hconj] at hp
    let n := C + 2 * length A B a + 1
    have hlow := three_mul_le_length_conjugate_cyclic_pow A B w hij a hp n
    have hupp := hupper n
    rw [hconj] at hupp
    dsimp [n] at hlow hupp
    omega

end CommutativeProjection

end ContinuousRectangleTilings.ReducedWords

namespace ContinuousRectangleTilings.BarFreeProduct



/-- The slope-two estimate and a vanishing vertical residue force the
horizontal-factor alternative, with no assumptions about a presentation. -/
theorem conjugate_horizontal_factor_of_power_bound {p q : ℕ} (g : BarFreeProduct p q)
    (hp : (residues g).2 = 1) (C : ℕ)
    (hupper : ∀ n : ℕ, syllableLength (g ^ n) ≤ 2 * n + C) :
    ∃ (a : BarFreeProduct p q) (x : Multiplicative (ZMod p)),
      g = a * Monoid.Coprod.inl x * a⁻¹ := by
  apply ReducedWords.conjugate_inl_of_rightProjection_eq_one_of_power_bound _ _ g _ C hupper
  rwa [ReducedWords.rightProjection_eq_snd_toProd]

/-- In particular, such an element has order dividing the horizontal bar length. -/
theorem horizontal_power_eq_one_of_power_bound {p q : ℕ} (g : BarFreeProduct p q)
    (hp : (residues g).2 = 1) (C : ℕ)
    (hupper : ∀ n : ℕ, syllableLength (g ^ n) ≤ 2 * n + C) : g ^ p = 1 := by
  obtain ⟨a, x, rfl⟩ := conjugate_horizontal_factor_of_power_bound g hp C hupper
  have hx : x ^ p = 1 := by
    change Multiplicative.ofAdd (x.toAdd) ^ p = 1
    rw [← ofAdd_nsmul]
    simp [nsmul_eq_mul]
  rw [conj_pow, ← map_pow, hx, map_one]
  simp

end ContinuousRectangleTilings.BarFreeProduct

/-!
# Periodic bar cocycle loops

The two axis periods commute under the actual cocycle. If the period is
one modulo both lengths, the product has two nontrivial residues, whereas
every torsion element has at least one trivial residue.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

namespace ReducedWords

universe u

/-- A torsion element in the binary coproduct is conjugate into a factor.
A reduced cyclic core with different endpoint factors has positive linear
power growth. -/
theorem conjugate_into_factor_of_isOfFinOrder {A B : Type u} [Group A] [Group B]
    [DecidableEq A] [DecidableEq B] (g : Monoid.Coprod A B) (hg : IsOfFinOrder g) :
    (∃ (a : Monoid.Coprod A B) (x : A), g = a * Monoid.Coprod.inl x * a⁻¹) ∨
    (∃ (a : Monoid.Coprod A B) (y : B), g = a * Monoid.Coprod.inr y * a⁻¹) := by
  obtain ⟨a, c, hconj, hc⟩ := exists_cyclic_reduction A B g
  rcases hc with rfl | ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨i, j, w, hij, rfl⟩
  · exact Or.inl ⟨a, 1, by simpa only [map_one] using hconj⟩
  · exact Or.inl ⟨a, x, hconj⟩
  · exact Or.inr ⟨a, y, hconj⟩
  · obtain ⟨n, hn, hpow⟩ := hg.exists_pow_eq_one
    let core := (binaryIndexedEquiv A B).symm w.prod
    change g = a * core * a⁻¹ at hconj
    rw [hconj, conj_pow] at hpow
    have hcore : core ^ n = 1 := by
      calc
        core ^ n = a⁻¹ * (a * core ^ n * a⁻¹) * a := by group
        _ = 1 := by rw [hpow]; simp
    have hlen : length A B (core ^ n) = n * w.toList.length := length_cyclic_pow A B w hij n
    rw [hcore, length_one] at hlen
    exact False.elim ((Nat.ne_of_gt (Nat.mul_pos hn (neWord_length_pos w))) hlen.symm)

end ReducedWords

namespace BarFreeProduct

theorem residues_conjugate {p q : ℕ} (a g : BarFreeProduct p q) :
    residues (a * g * a⁻¹) = residues g := by
  simp [mul_assoc]

theorem residue_eq_one_of_isOfFinOrder {p q : ℕ} (g : BarFreeProduct p q)
    (hg : IsOfFinOrder g) : (residues g).1 = 1 ∨ (residues g).2 = 1 := by
  rcases ReducedWords.conjugate_into_factor_of_isOfFinOrder g hg with
    ⟨a, x, h⟩ | ⟨a, y, h⟩
  · right
    rw [h, residues_conjugate, residues, Monoid.Coprod.toProd_apply_inl]
  · left
    rw [h, residues_conjugate, residues, Monoid.Coprod.toProd_apply_inr]

theorem not_isOfFinOrder_of_both_residues {p q : ℕ} (g : BarFreeProduct p q)
    (hleft : (residues g).1 ≠ 1) (hright : (residues g).2 ≠ 1) : ¬ IsOfFinOrder g := by
  intro hg
  exact (residue_eq_one_of_isOfFinOrder g hg).elim hleft hright

end BarFreeProduct

namespace BarCocycle

open BarFreeProduct

private theorem shiftTiling_neg_eq_of_eq {d : ℕ} {P : Finset (Box d)} (g : Site d)
    (x : TilingSpace P) (h : shiftTiling g x = x) : shiftTiling (-g) x = x := by
  apply Subtype.ext
  funext u
  have hu := congrArg (fun z : TilingSpace P => z.val (u + g)) h
  change x.val (u + g - g) = x.val (u + g) at hu
  change x.val (u - -g) = x.val u
  simpa only [sub_neg_eq_add, add_sub_cancel_right] using hu.symm

/-- The actual cocycle loop values along two periods of the same tiling commute. -/
theorem periodic_barPotentials_commute {p q : ℕ+} (x : TilingSpace (palette p q)) (m : ℤ)
    (hh : shiftTiling (![m, 0] : Site 2) x = x)
    (hv : shiftTiling (![0, m] : Site 2) x = x) :
    Commute ((barGridEdges x).potential m 0) ((barGridEdges x).potential 0 m) := by
  have hhor := barPotential_add x m 0 0 m
  have hver := barPotential_add x 0 m m 0
  simp only [add_zero, zero_add, shiftTiling_neg_eq_of_eq _ _ hh] at hhor
  simp only [add_zero, zero_add, shiftTiling_neg_eq_of_eq _ _ hv] at hver
  exact hhor.symm.trans hver

theorem residues_horizontal_axis_of_modEq_one {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℕ) (hm : Nat.ModEq (p : ℕ) m 1) :
    residues ((barGridEdges x).potential (m : ℤ) 0) = (Multiplicative.ofAdd 1, 1) := by
  have hc : (m : ZMod (p : ℕ)) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff m 1 (p : ℕ)).2 hm
  simp [residues_barPotential, hc]

theorem residues_vertical_axis_of_modEq_one {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℕ) (hm : Nat.ModEq (q : ℕ) m 1) :
    residues ((barGridEdges x).potential 0 (m : ℤ)) = (1, Multiplicative.ofAdd 1) := by
  have hc : (m : ZMod (q : ℕ)) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff m 1 (q : ℕ)).2 hm
  simp [residues_barPotential, hc]

/-- The product of the two axial cocycle values has infinite order when the
axis displacement is one modulo both bar lengths. -/
theorem periodic_barPotentials_mul_infiniteOrder {p q : ℕ+} (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ))
    (x : TilingSpace (palette p q)) (m : ℕ)
    (hmp : Nat.ModEq (p : ℕ) m 1) (hmq : Nat.ModEq (q : ℕ) m 1) :
    ¬ IsOfFinOrder (((barGridEdges x).potential (m : ℤ) 0) *
      ((barGridEdges x).potential 0 (m : ℤ))) := by
  letI : Fact (1 < (p : ℕ)) := ⟨hp⟩
  letI : Fact (1 < (q : ℕ)) := ⟨hq⟩
  let H := (barGridEdges x).potential (m : ℤ) 0
  let V := (barGridEdges x).potential 0 (m : ℤ)
  have hH : residues H = (Multiplicative.ofAdd 1, 1) := residues_horizontal_axis_of_modEq_one x m hmp
  have hV : residues V = (1, Multiplicative.ofAdd 1) := residues_vertical_axis_of_modEq_one x m hmq
  have hleft : Multiplicative.ofAdd (1 : ZMod (p : ℕ)) ≠ 1 :=
    fun h => one_ne_zero (congrArg (fun z : Multiplicative (ZMod (p : ℕ)) => z.toAdd) h)
  have hright : Multiplicative.ofAdd (1 : ZMod (q : ℕ)) ≠ 1 :=
    fun h => one_ne_zero (congrArg (fun z : Multiplicative (ZMod (q : ℕ)) => z.toAdd) h)
  change ¬ IsOfFinOrder (H * V)
  apply not_isOfFinOrder_of_both_residues
  · rw [map_mul, hH, hV]
    simpa only [Prod.fst_mul, mul_one] using hleft
  · rw [map_mul, hH, hV]
    simpa only [Prod.snd_mul, one_mul] using hright



end BarCocycle

end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings.BarCocycle

open BarFreeProduct

private theorem pathLength_le {p q : ℕ} (a b : BarFreeProduct p q)
    (P : ℕ → BarFreeProduct p q) (tag : ℕ → ℕ)
    (h0 : P 0 = 1) (hstep : ∀ n, P (n + 1) = P n * ((b ^ tag n)⁻¹ * a * b ^ tag n))
    (ha : syllableLength a ≤ 1) (hb : ∀ n, syllableLength (b ^ n) ≤ 1)
    (hbb : ∀ n m, syllableLength (b ^ n * (b ^ m)⁻¹) ≤ 1) (n : ℕ) :
    syllableLength (P n) ≤ 2 * n + 2 := by
  let Q (i : ℕ) := P i * (b ^ tag i)⁻¹
  have hQ (i : ℕ) : syllableLength (Q i) ≤ 2 * i + 1 := by
    induction i with
    | zero =>
      simpa [Q, h0] using hb (tag 0)
    | succ i ih =>
      have hnext : Q (i + 1) = Q i * a * (b ^ tag i * (b ^ tag (i + 1))⁻¹) := by
        simp only [Q, hstep, mul_assoc]
      rw [hnext]
      have h1 := syllableLength_mul (Q i * a) (b ^ tag i * (b ^ tag (i + 1))⁻¹)
      have h2 := syllableLength_mul (Q i) a
      have h3 := hbb (tag i) (tag (i + 1))
      omega
  have he : P n = Q n * b ^ tag n := by simp [Q, mul_assoc]
  calc
    syllableLength (P n) = syllableLength (Q n * b ^ tag n) := congrArg syllableLength he
    _ ≤ syllableLength (Q n) + syllableLength (b ^ tag n) := syllableLength_mul _ _
    _ ≤ _ := by have := hQ n; have := hb (tag n); omega



private theorem vertical_pair_pow_length {p q : ℕ} (n m : ℕ) :
    syllableLength ((verticalGenerator : BarFreeProduct p q) ^ n *
      ((verticalGenerator : BarFreeProduct p q) ^ m)⁻¹) ≤ 1 := by
  let a : Multiplicative (ZMod q) := Multiplicative.ofAdd 1
  let i : Multiplicative (ZMod q) →* BarFreeProduct p q := Monoid.Coprod.inr
  have he : i (a ^ n * (a ^ m)⁻¹) = i a ^ n * (i a ^ m)⁻¹ := by
    simp only [map_mul, map_inv, map_pow]
  change syllableLength (i a ^ n * (i a ^ m)⁻¹) ≤ 1
  rw [← he]
  exact ReducedWords.length_inr_le _ _ _

/-- The planar bar cocycle has syllable growth at most two per horizontal step. -/
theorem horizontal_barPotential_length_le {p q : ℕ+}
    (x : TilingSpace (palette p q)) (n : ℕ) :
    syllableLength ((barGridEdges x).potential (n : ℤ) 0) ≤ 2 * n + 2 := by
  let h : BarFreeProduct (p : ℕ) (q : ℕ) := horizontalGenerator
  let v : BarFreeProduct (p : ℕ) (q : ℕ) := verticalGenerator
  let P (i : ℕ) := (barGridEdges x).potential (i : ℤ) 0
  let tag (i : ℕ) := offsetCoordinate (x.val (![i, 0] : Site 2)) 1
  refine pathLength_le h v P tag (by simp [P]) ?_ ?_ syllableLength_vertical_pow_le
    vertical_pair_pow_length n
  · intro i
    simpa only [P, tag, Nat.cast_succ] using
      (barGridEdges x).potential_step_horizontal (i : ℤ) 0
  · simpa [h] using (syllableLength_horizontal_pow_le (p := (p : ℕ)) (q := (q : ℕ)) 1)



end ContinuousRectangleTilings.BarCocycle

/-!
# Periodic rows and powers of the bar cocycle

Only the labels on the horizontal axis must be periodic. The complete tiling
need not be periodic in either direction.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

namespace FlatGridEdges

variable {G : Type*} [Group G]

/-- Agreement on the horizontal-axis edges gives agreement of potentials
on that axis, including negative coordinates. -/
theorem potential_eq_of_horizontal_zero_eq (E F : FlatGridEdges G)
    (hrow : ∀ i : ℤ, E.horizontal i 0 = F.horizontal i 0) (i : ℤ) :
    E.potential i 0 = F.potential i 0 := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih => rw [potential_step_horizontal, potential_step_horizontal, ih, hrow]
  | pred n ih =>
    apply mul_right_cancel (b := E.horizontal (-(n : ℤ) - 1) 0)
    rw [← potential_step_horizontal, hrow, ← potential_step_horizontal,
      show -(n : ℤ) - 1 + 1 = -(n : ℤ) by omega]
    exact ih

end FlatGridEdges

namespace BarCocycle

open BarFreeProduct



theorem barPotential_eq_of_row_eq {p q : ℕ+} (x y : TilingSpace (palette p q))
    (hrow : ∀ i : ℤ, x.val (![i, 0] : Site 2) = y.val (![i, 0] : Site 2)) (i : ℤ) :
    (barGridEdges x).potential i 0 = (barGridEdges y).potential i 0 := by
  apply FlatGridEdges.potential_eq_of_horizontal_zero_eq
  intro j
  change horizontalEdge (horizontalGenerator : BarFreeProduct (p : ℕ) (q : ℕ))
    verticalGenerator x.val (![j, 0] : Site 2) =
    horizontalEdge (horizontalGenerator : BarFreeProduct (p : ℕ) (q : ℕ))
      verticalGenerator y.val (![j, 0] : Site 2)
  simp only [horizontalEdge, hrow j]

/-- The group cocycle identity along a periodic row. -/
theorem barPotential_add_of_row_periodic {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℤ) (hperiod : RowPeriodic x m) (i : ℤ) :
    (barGridEdges x).potential (m + i) 0 =
      (barGridEdges x).potential m 0 * (barGridEdges x).potential i 0 := by
  have hrow : ∀ j : ℤ,
      (shiftTiling (-(![m, 0] : Site 2)) x).val (![j, 0] : Site 2) =
        x.val (![j, 0] : Site 2) := by
    intro j
    change x.val ((![j, 0] : Site 2) - -(![m, 0] : Site 2)) = _
    rw [sub_neg_eq_add]
    have hs : (![j, 0] : Site 2) + (![m, 0] : Site 2) = (![j + m, 0] : Site 2) := by
      funext k
      fin_cases k <;> simp
    rw [hs]
    exact hperiod j
  have h := barPotential_add x m 0 i 0
  rw [barPotential_eq_of_row_eq _ _ hrow] at h
  simpa only [add_zero] using h

/-- Repeating a row period repeats the actual holonomy multiplicatively. -/
theorem barPotential_period_mul {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℕ) (hperiod : RowPeriodic x (m : ℤ)) (n : ℕ) :
    (barGridEdges x).potential ((m * n : ℕ) : ℤ) 0 =
      ((barGridEdges x).potential (m : ℤ) 0) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := barPotential_add_of_row_periodic x (m : ℤ) hperiod ((m * n : ℕ) : ℤ)
    rw [ih] at h
    simpa only [Nat.mul_succ, Nat.cast_add, add_comm (m : ℤ), pow_succ'] using h

/-- An exact period-root relation transfers the horizontal slope-two bound
to every power of the root. Division by the period leaves a bounded remainder. -/
theorem periodic_row_root_length_le {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℕ) (hm : 0 < m) (hperiod : RowPeriodic x (m : ℤ))
    (a g : BarFreeProduct (p : ℕ) (q : ℕ))
    (hroot : (barGridEdges x).potential (m : ℤ) 0 = a * g ^ m * a⁻¹) (n : ℕ) :
    syllableLength (g ^ n) ≤
      2 * n + (2 + 2 * syllableLength a + m * syllableLength g) := by
  have hlarge (k : ℕ) : syllableLength (g ^ (m * k)) ≤ 2 * (m * k) + 2 + 2 * syllableLength a := by
    have hpow : ((barGridEdges x).potential (m : ℤ) 0) ^ k = a * g ^ (m * k) * a⁻¹ := by
      rw [hroot, conj_pow, ← pow_mul]
    have hupper : syllableLength (((barGridEdges x).potential (m : ℤ) 0) ^ k) ≤ 2 * (m * k) + 2 := by
      rw [← barPotential_period_mul x m hperiod k]
      exact horizontal_barPotential_length_le x (m * k)
    have hlower := syllableLength_le_conjugate a (g ^ (m * k))
    rw [← hpow] at hlower
    omega
  have hdecomp : m * (n / m) + n % m = n := Nat.div_add_mod n m
  have hmod : n % m < m := Nat.mod_lt n hm
  have hremainder : syllableLength (g ^ (n % m)) ≤ m * syllableLength g := by
    have h := ReducedWords.length_pow_le _ _ g (n % m)
    exact le_trans h (Nat.mul_le_mul_right _ (Nat.le_of_lt hmod))
  have htri := syllableLength_mul (g ^ (m * (n / m))) (g ^ (n % m))
  rw [← pow_add, hdecomp] at htri
  have hblock := hlarge (n / m)
  omega

private theorem multiplicative_zmod_pow_of_modEq_one {q m : ℕ}
    (hm : Nat.ModEq q m 1) (b : Multiplicative (ZMod q)) : b ^ m = b := by
  have hc : (m : ZMod q) = 1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff m 1 q).2 hm
  change Multiplicative.ofAdd b.toAdd ^ m = Multiplicative.ofAdd b.toAdd
  rw [← ofAdd_nsmul]
  congr 1
  simp [nsmul_eq_mul, hc]

/-- A row period congruent to one modulo the vertical bar length forces
the root's vertical residue to vanish. -/
theorem vertical_residue_periodic_row_root {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℕ) (hmq : Nat.ModEq (q : ℕ) m 1)
    (a g : BarFreeProduct (p : ℕ) (q : ℕ))
    (hroot : (barGridEdges x).potential (m : ℤ) 0 = a * g ^ m * a⁻¹) :
    (residues g).2 = 1 := by
  have h := congrArg (ReducedWords.rightProjection (Multiplicative (ZMod (p : ℕ)))
    (Multiplicative (ZMod (q : ℕ)))) hroot
  rw [ReducedWords.rightProjection_conjugate, map_pow,
    multiplicative_zmod_pow_of_modEq_one hmq] at h
  simp only [ReducedWords.rightProjection_eq_snd_toProd] at h
  have hzero : (residues ((barGridEdges x).potential (m : ℤ) 0)).2 = 1 := by
    rw [residues_barPotential]
    simp
  change (residues ((barGridEdges x).potential (m : ℤ) 0)).2 = _ at h
  exact h.symm.trans hzero

/-- The period-root relation in a periodic bar row cannot have an
infinite-order root: its horizontal bar-length power already equals one. -/
theorem periodic_row_root_horizontal_power_eq_one {p q : ℕ+}
    (x : TilingSpace (palette p q)) (m : ℕ) (hm : 0 < m)
    (hperiod : RowPeriodic x (m : ℤ)) (hmq : Nat.ModEq (q : ℕ) m 1)
    (a g : BarFreeProduct (p : ℕ) (q : ℕ))
    (hroot : (barGridEdges x).potential (m : ℤ) 0 = a * g ^ m * a⁻¹) :
    g ^ (p : ℕ) = 1 := by
  apply horizontal_power_eq_one_of_power_bound g
    (vertical_residue_periodic_row_root x m hmq a g hroot)
    (2 + 2 * syllableLength a + m * syllableLength g)
  exact periodic_row_root_length_le x m hm hperiod a g hroot

end BarCocycle

end ContinuousRectangleTilings

/-!
# Repeated reduced words and common roots

This module keeps the primary group as Mathlib's coproduct and records the
word-level data needed to compare conjugate nonzero powers.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings.CommonRoots

open Monoid.CoprodI

universe u v







theorem wordPower_succ {α : Type u} (w : List α) (n : ℕ) :
    wordPower w (n + 1) = w ++ wordPower w n := by
  simp only [wordPower, pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_ofList]



theorem wordPower_add {α : Type u} (w : List α) (m n : ℕ) :
    wordPower w (m + n) = wordPower w m ++ wordPower w n := by
  simp only [wordPower, pow_add, FreeMonoid.toList_mul]

theorem wordPower_mul {α : Type u} (w : List α) (m n : ℕ) :
    wordPower w (m * n) = wordPower (wordPower w m) n := by
  simp only [wordPower, FreeMonoid.ofList_toList, pow_mul]



theorem wordPower_prefix {α : Type u} (w : List α) (n : ℕ) :
    wordPower w n <+: wordPower w (n + 1) := by
  rw [wordPower_succ']
  exact List.prefix_append _ _

theorem word_prefix_wordPower {α : Type u} (w : List α) {n : ℕ} (hn : 0 < n) :
    w <+: wordPower w n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  rw [wordPower_succ]
  exact List.prefix_append _ _

theorem wordPower_getElem? {α : Type u} (w : List α) (n i : ℕ)
    (hi : i < (wordPower w n).length) :
    (wordPower w n)[i]? = w[i % w.length]? := by
  induction n generalizing i with
  | zero => simp at hi
  | succ n ih =>
    rw [wordPower_succ]
    by_cases hsmall : i < w.length
    · rw [List.getElem?_append_left hsmall, Nat.mod_eq_of_lt hsmall]
    · have hlarge : w.length ≤ i := Nat.le_of_not_lt hsmall
      rw [List.getElem?_append_right hlarge]
      rw [ih (i - w.length) (by
        simp only [wordPower_length, Nat.add_mul, Nat.one_mul] at hi ⊢
        omega)]
      rw [← Nat.mod_eq_sub_mod hlarge]

/-- Every repeated list has the length of one copy as a period. -/
theorem wordPower_hasPeriod {α : Type u} (w : List α) (n : ℕ) :
    List.HasPeriod (wordPower w n) w.length := by
  cases n with
  | zero => simp
  | succ n =>
    have ht : (wordPower w (n + 1)).take w.length = w := by
      rw [wordPower_succ]
      simp
    change wordPower w (n + 1) <+:
      (wordPower w (n + 1)).take w.length ++ wordPower w (n + 1)
    rw [ht, ← wordPower_succ]
    exact wordPower_prefix w (n + 1)

/-- A word whose period divides its length is an exact power of its prefix. -/
theorem word_eq_wordPower_take_of_period_dvd {α : Type u} (w : List α) (p : ℕ)
    (hperiod : List.HasPeriod w p) (hdvd : p ∣ w.length) :
    w = wordPower (w.take p) (w.length / p) := by
  by_cases hw : w = []
  · subst w
    simp
  have hlenpos : 0 < w.length := Nat.pos_of_ne_zero (fun h => hw (List.length_eq_zero_iff.mp h))
  have hp : 0 < p := by
    by_contra h
    have hz : p = 0 := by omega
    rw [hz, zero_dvd_iff] at hdvd
    omega
  have hple : p ≤ w.length := Nat.le_of_dvd hlenpos hdvd
  have htake : (w.take p).length = p := by simp only [List.length_take, Nat.min_eq_left hple]
  have hpowlen : (wordPower (w.take p) (w.length / p)).length = w.length := by
    rw [wordPower_length, htake, Nat.div_mul_cancel hdvd]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length
  · have hipow : i < (wordPower (w.take p) (w.length / p)).length := by rwa [hpowlen]
    rw [wordPower_getElem? _ _ _ hipow, htake,
      List.getElem?_take_of_lt (Nat.mod_lt i hp)]
    exact (hperiod.getElem?_mod p i w hi).symm
  · have hipow : (wordPower (w.take p) (w.length / p)).length ≤ i := by omega
    simp only [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hi),
      List.getElem?_eq_none_iff.mpr hipow]

/-- Equal nonzero powers of nonempty words have an actual common word root.
The chosen root has the gcd of the two word lengths. -/
theorem common_word_root_of_power_eq {α : Type u} (u v : List α)
    (hu : u ≠ []) (hv : v ≠ []) (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (heq : wordPower u a = wordPower v b) :
    ∃ w : List α, w.length = u.length.gcd v.length ∧
      u = wordPower w (u.length / (u.length.gcd v.length)) ∧
      v = wordPower w (v.length / (u.length.gcd v.length)) := by
  let W := wordPower u (2 * a)
  have hdouble : W = wordPower v (2 * b) := by
    simp only [W, two_mul, wordPower_add, heq]
  have hlen : a * u.length = b * v.length := by
    simpa only [wordPower_length] using congrArg List.length heq
  have huW : u.length ≤ a * u.length := Nat.le_mul_of_pos_left _ ha
  have hvW : v.length ≤ b * v.length := Nat.le_mul_of_pos_left _ hb
  have hlong : u.length + v.length - u.length.gcd v.length ≤ W.length := by
    simp only [W, wordPower_length]
    exact le_trans (Nat.sub_le _ _) (by nlinarith)
  have hperu : List.HasPeriod W u.length := wordPower_hasPeriod u (2 * a)
  have hperv : List.HasPeriod W v.length := by rw [hdouble]; exact wordPower_hasPeriod v (2 * b)
  have hper := hperu.gcd hperv hlong
  have hup : u <+: W := word_prefix_wordPower u (by omega)
  have hvp : v <+: W := by rw [hdouble]; exact word_prefix_wordPower v (by omega)
  have hpu : List.HasPeriod u (u.length.gcd v.length) := hper.infix hup.isInfix
  have hpv : List.HasPeriod v (u.length.gcd v.length) := hper.infix hvp.isInfix
  have hulen : 0 < u.length := Nat.pos_of_ne_zero (fun h => hu (List.length_eq_zero_iff.mp h))
  have hgu : u.length.gcd v.length ≤ u.length := Nat.gcd_le_left _ hulen
  have hgv : u.length.gcd v.length ≤ v.length := Nat.le_of_dvd
    (Nat.pos_of_ne_zero (fun h => hv (List.length_eq_zero_iff.mp h))) (Nat.gcd_dvd_right _ _)
  have hroot : u.take (u.length.gcd v.length) = v.take (u.length.gcd v.length) := by
    obtain ⟨s, hs⟩ := hup
    obtain ⟨t, ht⟩ := hvp
    have h₁ := congrArg (List.take (u.length.gcd v.length)) hs
    have h₂ := congrArg (List.take (u.length.gcd v.length)) ht
    rw [List.take_append_of_le_length hgu] at h₁
    rw [List.take_append_of_le_length hgv] at h₂
    exact h₁.trans h₂.symm
  refine ⟨u.take (u.length.gcd v.length), ?_,
    word_eq_wordPower_take_of_period_dvd u _ hpu (Nat.gcd_dvd_left _ _), ?_⟩
  · simp only [List.length_take, Nat.min_eq_left hgu]
  · rw [hroot]
    exact word_eq_wordPower_take_of_period_dvd v _ hpv (Nat.gcd_dvd_right _ _)

/-- Coprime power exponents determine the exponents of a common word root. -/
theorem common_word_root_of_coprime_power_eq {α : Type u} (u v : List α)
    (hu : u ≠ []) (hv : v ≠ []) (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hc : Nat.Coprime m n) (heq : wordPower u m = wordPower v n) :
    ∃ w : List α, u = wordPower w n ∧ v = wordPower w m := by
  have hlen : m * u.length = n * v.length := by
    simpa only [wordPower_length] using congrArg List.length heq
  have hndiv : n ∣ u.length := hc.symm.dvd_of_dvd_mul_left (by
    rw [hlen]
    exact ⟨v.length, rfl⟩)
  obtain ⟨t, ht⟩ := hndiv
  have hvt : v.length = m * t := by
    apply Nat.eq_of_mul_eq_mul_left hn
    calc
      n * v.length = m * u.length := hlen.symm
      _ = n * (m * t) := by rw [ht]; ac_rfl
  have htpos : 0 < t := by
    have hulen : 0 < u.length := Nat.pos_of_ne_zero (fun h => hu (List.length_eq_zero_iff.mp h))
    rw [ht] at hulen
    nlinarith
  have hgt : u.length.gcd v.length = t := by
    rw [ht, hvt, Nat.gcd_mul_right, hc.symm.gcd_eq_one, one_mul]
  obtain ⟨w, hwlen, hwu, hwv⟩ := common_word_root_of_power_eq u v hu hv m n hm hn heq
  rw [hgt] at hwu hwv
  refine ⟨w, ?_, ?_⟩
  · simpa only [ht, Nat.mul_div_left _ htpos] using hwu
  · simpa only [hvt, Nat.mul_div_left _ htpos] using hwv



theorem wordPower_cons_append {α : Type u} (a : α) (l : List α) (n : ℕ) :
    wordPower (a :: l) n ++ [a] = a :: wordPower (l ++ [a]) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [wordPower_succ, List.cons_append, List.append_assoc, ih, List.nil_append]

/-- Rotation commutes with repetition, even when the rotation exceeds one copy. -/
theorem wordPower_rotate_one {α : Type u} (w : List α) (n : ℕ) :
    (wordPower w n).rotate 1 = wordPower (w.rotate 1) n := by
  cases w with
  | nil => simp
  | cons a l =>
    cases n with
    | zero => simp
    | succ n =>
      rw [wordPower_succ, List.cons_append, List.rotate_cons_succ, List.rotate_zero,
        List.rotate_cons_succ, List.rotate_zero]
      rw [List.append_assoc, wordPower_cons_append]
      simp only [wordPower_succ, List.append_assoc, List.cons_append, List.nil_append]

theorem wordPower_rotate {α : Type u} (w : List α) (n k : ℕ) :
    (wordPower w n).rotate k = wordPower (w.rotate k) n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show k + 1 = k + 1 by rfl, ← List.rotate_rotate, ih, wordPower_rotate_one,
      List.rotate_rotate]

/-- Taking equal positive powers is injective on lists. -/
theorem wordPower_injective {α : Type u} (u v : List α) (n : ℕ) (hn : 0 < n)
    (heq : wordPower u n = wordPower v n) : u = v := by
  have hlen : u.length = v.length := Nat.eq_of_mul_eq_mul_left hn (by
    simpa only [wordPower_length] using congrArg List.length heq)
  have ht (w : List α) : (wordPower w n).take w.length = w := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [wordPower_succ]
    simp
  have h := congrArg (List.take u.length) heq
  rw [ht u, hlen, ht v] at h
  exact h

/-- A common repetition factor can be cancelled before taking roots. -/
theorem common_word_root_of_scaled_coprime_power_eq {α : Type u} (u v : List α)
    (hu : u ≠ []) (hv : v ≠ []) (m n r : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hr : 0 < r) (hc : Nat.Coprime m n)
    (heq : wordPower u (r * m) = wordPower v (r * n)) :
    ∃ w : List α, u = wordPower w n ∧ v = wordPower w m := by
  apply common_word_root_of_coprime_power_eq u v hu hv m n hm hn hc
  apply wordPower_injective _ _ r hr
  simpa only [← wordPower_mul, Nat.mul_comm m r, Nat.mul_comm n r] using heq

/-- Rotated equal powers have common word roots after rotating one base word. -/
theorem common_word_root_of_rotated_scaled_coprime_powers {α : Type u} (u v : List α)
    (hu : u ≠ []) (hv : v ≠ []) (m n r : ℕ) (hm : 0 < m) (hn : 0 < n)
    (hr : 0 < r) (hc : Nat.Coprime m n)
    (heq : wordPower u (r * m) ~r wordPower v (r * n)) :
    ∃ (k : ℕ) (w : List α), u.rotate k = wordPower w n ∧ v = wordPower w m := by
  obtain ⟨k, hk⟩ := heq
  rw [wordPower_rotate] at hk
  obtain ⟨w, hwu, hwv⟩ := common_word_root_of_scaled_coprime_power_eq
    (u.rotate k) v (fun h => hu (List.rotate_eq_nil_iff.mp h)) hv m n r hm hn hr hc hk
  exact ⟨k, w, hwu, hwv⟩

/-- Rotating a list of group elements conjugates its product. -/
theorem isConj_prod_of_isRotated {G : Type u} [Group G] (l₁ l₂ : List G)
    (h : l₁ ~r l₂) : IsConj l₁.prod l₂.prod := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod, List.prod_append]
  have hsplit : (l₁.take (n % l₁.length)).prod * (l₁.drop (n % l₁.length)).prod = l₁.prod := by
    rw [← List.prod_append, List.take_append_drop]
  apply isConj_iff.mpr
  refine ⟨(l₁.take (n % l₁.length)).prod⁻¹, ?_⟩
  rw [← hsplit]
  group

section Indexed

variable {ι : Type u} {M : ι → Type v} [∀ i, Group (M i)]
    [DecidableEq ι] [∀ i, DecidableEq (M i)]

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem neWord_uncons {i j : ι} (w : NeWord M i j) :
    (i = j ∧ ∃ a : M i, a ≠ 1 ∧ w.toList = [⟨i, a⟩] ∧ w.prod = Monoid.CoprodI.of a) ∨
    ∃ (k : ι) (a : M i), a ≠ 1 ∧ ∃ tail : NeWord M k j,
      i ≠ k ∧ w.toList = ⟨i, a⟩ :: tail.toList ∧
        w.prod = Monoid.CoprodI.of a * tail.prod := by
  induction w with
  | singleton a ha => exact Or.inl ⟨rfl, a, ha, rfl, NeWord.prod_singleton a ha⟩
  | @append i j k l w₁ hne w₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨rfl, a, ha, hlist, hprod⟩ | ⟨t, a, ha, tail, hit, hlist, hprod⟩
    · exact Or.inr ⟨k, a, ha, w₂, hne, by simp only [NeWord.toList, hlist, List.singleton_append],
        by rw [NeWord.append_prod, hprod]⟩
    · refine Or.inr ⟨t, a, ha, NeWord.append tail hne w₂, hit, ?_, ?_⟩
      · simp only [NeWord.toList, hlist, List.cons_append]
      · simp only [NeWord.append_prod, hprod, mul_assoc]

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem neWord_unsnoc {i j : ι} (w : NeWord M i j) :
    (i = j ∧ ∃ a : M j, a ≠ 1 ∧ w.toList = [⟨j, a⟩] ∧ w.prod = Monoid.CoprodI.of a) ∨
    ∃ (k : ι) (a : M j), a ≠ 1 ∧ ∃ init : NeWord M i k,
      k ≠ j ∧ w.toList = init.toList ++ [⟨j, a⟩] ∧
        w.prod = init.prod * Monoid.CoprodI.of a := by
  induction w with
  | singleton a ha => exact Or.inl ⟨rfl, a, ha, rfl, NeWord.prod_singleton a ha⟩
  | @append i j k l w₁ hne w₂ ih₁ ih₂ =>
    rcases ih₂ with ⟨rfl, a, ha, hlist, hprod⟩ | ⟨t, a, ha, init, htl, hlist, hprod⟩
    · exact Or.inr ⟨j, a, ha, w₁, hne, by simp only [NeWord.toList, hlist],
        by rw [NeWord.append_prod, hprod]⟩
    · refine Or.inr ⟨t, a, ha, NeWord.append w₁ hne init, htl, ?_, ?_⟩
      · simp only [NeWord.toList, hlist, List.append_assoc]
      · simp only [NeWord.append_prod, hprod, mul_assoc]

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem neWord_inv_toList {i j : ι} (w : NeWord M i j) :
    w.inv.toList = w.toList.reverse.map (fun a : Σ i, M i => ⟨a.1, a.2⁻¹⟩) := by
  induction w with
  | singleton a ha => rfl
  | append w₁ hne w₂ ih₁ ih₂ =>
    simp only [NeWord.inv, NeWord.toList, List.reverse_append, List.map_append, ih₁, ih₂]

theorem neWord_indices_eq_of_prod_eq {i j k l : ι} (w : NeWord M i j) (v : NeWord M k l)
    (h : w.prod = v.prod) : i = k ∧ j = l := by
  have hw := congrArg (fun g => (Word.equiv g).toList) h
  change (Word.equiv w.toWord.prod).toList = (Word.equiv v.toWord.prod).toList at hw
  simp only [ReducedWords.word_equiv_prod] at hw
  change w.toList = v.toList at hw
  constructor
  · simpa only [NeWord.toList_head?, Option.map_some, Option.some.injEq] using
      congrArg (fun l : List (Σ i, M i) => l.head?.map Sigma.fst) hw
  · simpa only [NeWord.toList_getLast?, Option.map_some, Option.some.injEq] using
      congrArg (fun l : List (Σ i, M i) => l.getLast?.map Sigma.fst) hw

theorem neWord_toList_eq_of_prod_eq {i j k l : ι} (w : NeWord M i j) (v : NeWord M k l)
    (h : w.prod = v.prod) : w.toList = v.toList := by
  have hw := congrArg (fun g => (Word.equiv g).toList) h
  change (Word.equiv w.toWord.prod).toList = (Word.equiv v.toWord.prod).toList at hw
  simpa only [ReducedWords.word_equiv_prod] using hw

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem neWord_inv_inv_toList {i j : ι} (w : NeWord M i j) : w.inv.inv.toList = w.toList := by
  induction w with
  | singleton a ha => simp only [NeWord.inv, NeWord.toList, inv_inv]
  | append w₁ hne w₂ ih₁ ih₂ => simp only [NeWord.inv, NeWord.toList, ih₁, ih₂]

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem factor_conjugate_first {i j : ι} (w : NeWord M i j) (hij : i ≠ j)
    (x : M i) (hx : x ≠ 1) :
    (∃ (k : ι) (v : NeWord M k i), k ≠ i ∧
      Monoid.CoprodI.of x * w.prod * (Monoid.CoprodI.of x)⁻¹ = v.prod ∧ w.toList ~r v.toList) ∨
    ∃ v : NeWord M i i, Monoid.CoprodI.of x * w.prod * (Monoid.CoprodI.of x)⁻¹ = v.prod := by
  rcases neWord_uncons w with ⟨h, _⟩ | ⟨k, b, hb, tail, hik, hlist, hprod⟩
  · exact False.elim (hij h)
  · by_cases hxb : x * b = 1
    · have hof : Monoid.CoprodI.of x * Monoid.CoprodI.of b = 1 := by
        rw [← map_mul, hxb, map_one]
      have hxi : Monoid.CoprodI.of x = (Monoid.CoprodI.of b)⁻¹ := by
        apply mul_right_cancel (b := Monoid.CoprodI.of b)
        simpa only [inv_mul_cancel] using hof
      refine Or.inl ⟨k, NeWord.append tail hij.symm (NeWord.singleton b hb), hik.symm, ?_, ?_⟩
      · rw [hprod, NeWord.append_prod, NeWord.prod_singleton, hxi]
        group
      · simp only [hlist, NeWord.toList]
        exact List.IsRotated.cons_append_singleton
    · refine Or.inr ⟨NeWord.append
        (NeWord.append (NeWord.singleton (x * b) hxb) hik tail) hij.symm
        (NeWord.singleton x⁻¹ (inv_ne_one.mpr hx)), ?_⟩
      rw [hprod]
      simp only [NeWord.append_prod, NeWord.prod_singleton, map_mul, map_inv]
      group

omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
/-- Conjugating a cyclic word by one nonidentity factor either rotates it,
or gives a reduced word with both endpoint factors equal to that factor. -/
theorem factor_conjugate_cyclic {i j k : ι} (w : NeWord M i j) (hij : i ≠ j)
    (x : M k) (hx : x ≠ 1) :
    (∃ (s t : ι) (v : NeWord M s t), s ≠ t ∧
      Monoid.CoprodI.of x * w.prod * (Monoid.CoprodI.of x)⁻¹ = v.prod ∧ w.toList ~r v.toList) ∨
    ∃ v : NeWord M k k, Monoid.CoprodI.of x * w.prod * (Monoid.CoprodI.of x)⁻¹ = v.prod := by
  by_cases hki : k = i
  · subst k
    rcases factor_conjugate_first w hij x hx with ⟨s, v, hsi, hprod, hrot⟩ | hsame
    · exact Or.inl ⟨s, i, v, hsi, hprod, hrot⟩
    · exact Or.inr hsame
  · by_cases hkj : k = j
    · subst k
      rcases factor_conjugate_first w.inv hij.symm x hx with ⟨s, v, hsj, hprod, hrot⟩ | ⟨v, hprod⟩
      · refine Or.inl ⟨j, s, v.inv, hsj.symm, ?_, ?_⟩
        · simpa only [mul_inv_rev, inv_inv, NeWord.inv_prod, mul_assoc] using congrArg Inv.inv hprod
        · simpa only [← neWord_inv_toList, neWord_inv_inv_toList] using
            (hrot.reverse.map (fun a : Σ i, M i => (⟨a.1, a.2⁻¹⟩ : Σ i, M i)))
      · refine Or.inr ⟨v.inv, ?_⟩
        simpa only [mul_inv_rev, inv_inv, NeWord.inv_prod, mul_assoc] using congrArg Inv.inv hprod
    · refine Or.inr ⟨NeWord.append
        (NeWord.append (NeWord.singleton x hx) hki w) (Ne.symm hkj)
        (NeWord.singleton x⁻¹ (inv_ne_one.mpr hx)), ?_⟩
      simp only [NeWord.append_prod, NeWord.prod_singleton, map_inv]

/-- The conjugacy theorem for non-factor cyclically reduced free-product words:
conjugate products have syllable lists differing by a cyclic rotation. -/
theorem cyclic_isRotated_of_conjugate {i j k l : ι}
    (u : NeWord M i j) (v : NeWord M k l) (hij : i ≠ j) (hkl : k ≠ l)
    (a : Monoid.CoprodI M) (hconj : u.prod = a * v.prod * a⁻¹) :
    u.toList ~r v.toList := by
  suffices ∀ n : ℕ, ∀ a : Monoid.CoprodI M, ReducedWords.indexedLength a = n →
      ∀ {i j k l : ι} (u : NeWord M i j) (v : NeWord M k l), i ≠ j → k ≠ l →
        u.prod = a * v.prod * a⁻¹ → u.toList ~r v.toList from
    this _ a rfl u v hij hkl hconj
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a han i j k l u v hij hkl hconj
    by_cases ha : a = 1
    · have huv : u.prod = v.prod := by simpa only [ha, inv_one, one_mul, mul_one] using hconj
      rw [neWord_toList_eq_of_prod_eq u v huv]
    · have hne : Word.equiv a ≠ Word.empty := by
        intro heq
        have hp := congrArg Word.prod heq
        simp only [ReducedWords.prod_word_equiv, Word.prod_empty] at hp
        exact ha hp
      obtain ⟨s, t, z, hz⟩ := NeWord.of_word (Word.equiv a) hne
      have haz : a = z.prod := by
        have hp := congrArg Word.prod hz
        simpa only [ReducedWords.prod_word_equiv] using hp.symm
      rcases neWord_unsnoc z with ⟨hst, x, hx, hlist, hprod⟩ |
          ⟨r, x, hx, init, hrt, hlist, hprod⟩
      · have hax : a = Monoid.CoprodI.of x := haz.trans hprod
        rw [hax] at hconj
        rcases factor_conjugate_cyclic v hkl x hx with
          ⟨s', t', v', hst', hinner, hrot⟩ | ⟨v', hinner⟩
        · rw [neWord_toList_eq_of_prod_eq u v' (hconj.trans hinner)]
          exact hrot.symm
        · obtain ⟨hi, hj⟩ := neWord_indices_eq_of_prod_eq u v' (hconj.trans hinner)
          exact False.elim (hij (hi.trans hj.symm))
      · have hax : a = init.prod * Monoid.CoprodI.of x := haz.trans hprod
        have hshort : ReducedWords.indexedLength init.prod < n := by
          rw [← han, haz, ReducedWords.indexedLength_neWord_prod,
            ReducedWords.indexedLength_neWord_prod, hlist, List.length_append, List.length_singleton]
          omega
        have houter : u.prod = init.prod *
            (Monoid.CoprodI.of x * v.prod * (Monoid.CoprodI.of x)⁻¹) * init.prod⁻¹ := by
          rw [hconj, hax]
          group
        rcases factor_conjugate_cyclic v hkl x hx with
          ⟨s', t', v', hst', hinner, hrot⟩ | ⟨v', hinner⟩
        · rw [hinner] at houter
          exact (ih _ hshort init.prod rfl u v' hij hst' houter).trans hrot.symm
        · let full : NeWord M s s :=
            NeWord.append (NeWord.append init hrt v') hrt.symm init.inv
          have hfull : u.prod = full.prod := by
            rw [hinner] at houter
            simpa only [full, NeWord.append_prod, NeWord.inv_prod] using houter
          obtain ⟨hi, hj⟩ := neWord_indices_eq_of_prod_eq u full hfull
          exact False.elim (hij (hi.trans hj.symm))



omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem cyclicRepeat_toList {i j : ι} (w : NeWord M i j) (hij : i ≠ j) (n : ℕ) :
    (ReducedWords.cyclicRepeat w hij n).toList = wordPower w.toList (n + 1) := by
  induction n with
  | zero => simp [ReducedWords.cyclicRepeat]
  | succ n ih =>
    simp only [ReducedWords.cyclicRepeat, NeWord.toList, ih, wordPower_succ']





omit [DecidableEq ι] [∀ i, DecidableEq (M i)] in
theorem syllableProduct_wordPower (w : List (Σ i, M i)) (n : ℕ) :
    ((wordPower w n).map (fun a => Monoid.CoprodI.of a.snd)).prod =
      (w.map (fun a => Monoid.CoprodI.of a.snd)).prod ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [wordPower_succ', List.map_append, List.prod_append, ih, pow_succ]

/-- The common-root comparison for conjugate positive powers of cyclic words. -/
theorem common_root_of_conjugate_cyclic_powers {i j k l : ι}
    (u : NeWord M i j) (v : NeWord M k l) (hij : i ≠ j) (hkl : k ≠ l)
    (m n r : ℕ) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hc : Nat.Coprime m n)
    (a : Monoid.CoprodI M)
    (hconj : u.prod ^ (r * m) = a * v.prod ^ (r * n) * a⁻¹) :
    ∃ c : Monoid.CoprodI M, IsConj u.prod (c ^ n) ∧ IsConj v.prod (c ^ m) := by
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos hr hm))
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.mul_pos hr hn))
  have hs' : s + 1 = r * m := hs.symm
  have ht' : t + 1 = r * n := ht.symm
  let up := ReducedWords.cyclicRepeat u hij s
  let vp := ReducedWords.cyclicRepeat v hkl t
  have hp : up.prod = a * vp.prod * a⁻¹ := by
    simpa only [up, vp, ReducedWords.cyclicRepeat_prod, hs', ht'] using hconj
  have hrot := cyclic_isRotated_of_conjugate up vp hij hkl a hp
  have hrot' : wordPower u.toList (r * m) ~r wordPower v.toList (r * n) := by
    simpa only [up, vp, cyclicRepeat_toList, hs', ht'] using hrot
  obtain ⟨d, w, hwu, hwv⟩ := common_word_root_of_rotated_scaled_coprime_powers
    u.toList v.toList u.toList_ne_nil v.toList_ne_nil m n r hm hn hr hc hrot'
  let c : Monoid.CoprodI M := (w.map (fun a => Monoid.CoprodI.of a.snd)).prod
  refine ⟨c, ?_, ?_⟩
  · have hrotu : u.toList ~r wordPower w n := ⟨d, hwu⟩
    have h := isConj_prod_of_isRotated _ _ (hrotu.map (fun a => Monoid.CoprodI.of a.snd))
    simpa only [syllableProduct_wordPower] using h
  · have hprod : v.prod = c ^ m := by
      change (v.toList.map (fun a => Monoid.CoprodI.of a.snd)).prod = _
      rw [hwv, syllableProduct_wordPower]
    rw [hprod]

/-- In a free product of torsion groups, every infinite-order element has
a non-factor cyclically reduced conjugate. -/
theorem infinite_order_cyclic_reduction
    (hfactor : ∀ (i : ι) (x : M i), ∃ n : ℕ, 0 < n ∧ x ^ n = 1)
    (g : Monoid.CoprodI M) (hg : ¬ IsOfFinOrder g) :
    ∃ (a : Monoid.CoprodI M) (i j : ι) (w : NeWord M i j),
      i ≠ j ∧ g = a * w.prod * a⁻¹ := by
  obtain ⟨a, c, hconj, hc⟩ := ReducedWords.exists_indexed_cyclic_reduction g
  rcases hc with rfl | ⟨i, x, rfl⟩ | ⟨i, j, w, hij, rfl⟩
  · have heq : g = 1 := by simpa only [mul_one, mul_inv_cancel] using hconj
    exact False.elim (hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨1, by omega, by simp [heq]⟩))
  · obtain ⟨n, hn, hxn⟩ := hfactor i x
    apply False.elim
    apply hg
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨n, hn, ?_⟩
    rw [hconj, conj_pow, ← map_pow, hxn, map_one]
    simp
  · exact ⟨a, i, j, w, hij, hconj⟩

/-- Conjugate nonzero powers in a free product of torsion groups have a
common root with the exponents prescribed by the coprime power ratio. -/
theorem common_root_of_conjugate_powers
    (hfactor : ∀ (i : ι) (x : M i), ∃ n : ℕ, 0 < n ∧ x ^ n = 1)
    (g h : Monoid.CoprodI M) (hg : ¬ IsOfFinOrder g) (hh : ¬ IsOfFinOrder h)
    (m n r : ℕ) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hc : Nat.Coprime m n)
    (hpow : IsConj (g ^ (r * m)) (h ^ (r * n))) :
    ∃ c : Monoid.CoprodI M, IsConj g (c ^ n) ∧ IsConj h (c ^ m) := by
  obtain ⟨ag, i, j, u, hij, hgu⟩ := infinite_order_cyclic_reduction hfactor g hg
  obtain ⟨ah, k, l, v, hkl, hhv⟩ := infinite_order_cyclic_reduction hfactor h hh
  have hug : IsConj u.prod g := isConj_iff.mpr ⟨ag, hgu.symm⟩
  have hvh : IsConj v.prod h := isConj_iff.mpr ⟨ah, hhv.symm⟩
  have huv : IsConj (u.prod ^ (r * m)) (v.prod ^ (r * n)) :=
    (hug.pow _).trans (hpow.trans (hvh.pow _).symm)
  obtain ⟨a, ha⟩ := isConj_iff.mp huv.symm
  obtain ⟨c, huc, hvc⟩ := common_root_of_conjugate_cyclic_powers
    u v hij hkl m n r hm hn hr hc a ha.symm
  exact ⟨c, hug.symm.trans huc, hvh.symm.trans hvc⟩



end Indexed

end ContinuousRectangleTilings.CommonRoots

namespace ContinuousRectangleTilings.BarFreeProduct

private theorem indexed_factor_torsion {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∀ (i : Bool) (x : ReducedWords.Factor (Multiplicative (ZMod p)) (Multiplicative (ZMod q)) i),
      ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  intro i
  cases i with
  | false =>
    intro x
    change Multiplicative (ZMod p) at x
    refine ⟨p, hp, ?_⟩
    change Multiplicative.ofAdd x.toAdd ^ p = 1
    rw [← ofAdd_nsmul]
    simp [nsmul_eq_mul]
  | true =>
    intro x
    change Multiplicative (ZMod q) at x
    refine ⟨q, hq, ?_⟩
    change Multiplicative.ofAdd x.toAdd ^ q = 1
    rw [← ofAdd_nsmul]
    simp [nsmul_eq_mul]

/-- Common roots of conjugate positive powers in the actual cyclic-factor
free product. The coprime ratio m:n determines the root exponents n:m. -/
theorem exists_common_root_of_conjugate_powers {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (g h : BarFreeProduct p q) (hg : ¬ IsOfFinOrder g) (hh : ¬ IsOfFinOrder h)
    (m n r : ℕ) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hc : Nat.Coprime m n)
    (hpow : IsConj (g ^ (r * m)) (h ^ (r * n))) :
    ∃ c : BarFreeProduct p q, IsConj g (c ^ n) ∧ IsConj h (c ^ m) := by
  let e := ReducedWords.binaryIndexedEquiv (Multiplicative (ZMod p)) (Multiplicative (ZMod q))
  have hinf (x : BarFreeProduct p q) (hx : ¬ IsOfFinOrder x) : ¬ IsOfFinOrder (e x) := by
    intro hfin
    apply hx
    obtain ⟨k, hk, hpow⟩ := hfin.exists_pow_eq_one
    apply isOfFinOrder_iff_pow_eq_one.mpr
    refine ⟨k, hk, ?_⟩
    apply e.injective
    simpa only [map_pow, map_one] using hpow
  have hpow' : IsConj ((e g) ^ (r * m)) ((e h) ^ (r * n)) := by
    simpa only [map_pow] using e.toMonoidHom.map_isConj hpow
  obtain ⟨c, hgc, hhc⟩ := CommonRoots.common_root_of_conjugate_powers
    (indexed_factor_torsion hp hq) (e g) (e h) (hinf g hg) (hinf h hh)
    m n r hm hn hr hc hpow'
  refine ⟨e.symm c, ?_, ?_⟩
  · have hback := e.symm.toMonoidHom.map_isConj hgc
    change IsConj (e.symm (e g)) (e.symm (c ^ n)) at hback
    simpa only [MulEquiv.symm_apply_apply, map_pow] using hback
  · have hback := e.symm.toMonoidHom.map_isConj hhc
    change IsConj (e.symm (e h)) (e.symm (c ^ m)) at hback
    simpa only [MulEquiv.symm_apply_apply, map_pow] using hback

/-- The root can be chosen of infinite order, as forced by either original element. -/
theorem exists_common_infinite_root_of_conjugate_powers {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (g h : BarFreeProduct p q) (hg : ¬ IsOfFinOrder g) (hh : ¬ IsOfFinOrder h)
    (m n r : ℕ) (hm : 0 < m) (hn : 0 < n) (hr : 0 < r) (hc : Nat.Coprime m n)
    (hpow : IsConj (g ^ (r * m)) (h ^ (r * n))) :
    ∃ c : BarFreeProduct p q, ¬ IsOfFinOrder c ∧ IsConj g (c ^ n) ∧ IsConj h (c ^ m) := by
  obtain ⟨c, hgc, hhc⟩ := exists_common_root_of_conjugate_powers hp hq g h hg hh
    m n r hm hn hr hc hpow
  exact ⟨c, (fun hfin => hg (hgc.symm.isOfFinOrder hfin.pow)), hgc, hhc⟩

/-- Infinite-order elements with conjugate positive r-th powers are conjugate.
This is the m=n=1 case needed to orient the planar torus argument. -/
theorem isConj_of_isConj_pow_of_infinite_order {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (g h : BarFreeProduct p q) (hg : ¬ IsOfFinOrder g) (hh : ¬ IsOfFinOrder h)
    (r : ℕ) (hr : 0 < r) (hpow : IsConj (g ^ r) (h ^ r)) : IsConj g h := by
  obtain ⟨c, hgc, hhc⟩ := exists_common_root_of_conjugate_powers hp hq g h hg hh
    1 1 r (by omega) (by omega) hr (by decide) (by simpa only [mul_one] using hpow)
  simp only [pow_one] at hgc hhc
  exact hgc.trans hhc.symm

/-- The adjacent exponent form used for comparison of consecutive row periods. -/
theorem exists_common_root_of_conjugate_adjacent_powers {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (g h : BarFreeProduct p q) (hg : ¬ IsOfFinOrder g) (hh : ¬ IsOfFinOrder h)
    (k r : ℕ) (hk : 0 < k) (hr : 0 < r)
    (hpow : IsConj (g ^ (r * (k + 1))) (h ^ (r * k))) :
    ∃ c : BarFreeProduct p q, ¬ IsOfFinOrder c ∧ IsConj g (c ^ k) ∧ IsConj h (c ^ (k + 1)) := by
  apply exists_common_infinite_root_of_conjugate_powers hp hq g h hg hh
    (k + 1) k r (by omega) hk hr _ hpow
  simp [Nat.Coprime]

end ContinuousRectangleTilings.BarFreeProduct

set_option autoImplicit false

namespace ContinuousRectangleTilings.BarCocycle

open BarFreeProduct

private theorem torusQuotient_axis_period (m : ℕ) :
    torusQuotient 2 m (![(m : ℤ), 0] : Site 2) = 0 ∧
      torusQuotient 2 m (![0, (m : ℤ)] : Site 2) = 0 := by
  constructor <;> funext i <;> fin_cases i <;> simp [torusQuotient]

private theorem rowPeriodic_of_axis_period {p q : ℕ+} (x : TilingSpace (palette p q))
    (m : ℕ) (h : shiftTiling (![(m : ℤ), 0] : Site 2) x = x) :
    RowPeriodic x (m : ℤ) := by
  intro j
  have hval := congrFun (congrArg Subtype.val h) (![j + (m : ℤ), 0] : Site 2)
  change x.val ((![j + (m : ℤ), 0] : Site 2) - (![m, 0] : Site 2)) =
    x.val (![j + (m : ℤ), 0] : Site 2) at hval
  have he : (![j + (m : ℤ), 0] : Site 2) - (![m, 0] : Site 2) = (![j, 0] : Site 2) := by
    funext i
    fin_cases i <;> simp
  rw [he] at hval
  exact hval.symm

private theorem infinite_of_compared_powers {p q : ℕ} {u v a : BarFreeProduct p q}
    {m n : ℕ} (hn : 0 < n) (hu : ¬ IsOfFinOrder u)
    (he : u ^ n = a * v ^ m * a⁻¹) : ¬ IsOfFinOrder v := by
  intro hv
  obtain ⟨k, hk, heq⟩ := hv.exists_pow_eq_one
  apply hu
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨n * k, Nat.mul_pos hn hk, ?_⟩
  rw [pow_mul, he, conj_pow, ← pow_mul, Nat.mul_comm m k, pow_mul, heq]
  simp

private theorem horizontal_loop_infinite {p q : ℕ+}
    (hp : 1 < (p : ℕ)) (hq : 1 < (q : ℕ))
    (x : TilingSpace (palette p q)) (m : ℕ)
    (hmp : Nat.ModEq (p : ℕ) m 1) (hmq : Nat.ModEq (q : ℕ) m 1)
    (hh : shiftTiling (![(m : ℤ), 0] : Site 2) x = x)
    (hv : shiftTiling (![0, (m : ℤ)] : Site 2) x = x) :
    ¬ IsOfFinOrder ((barGridEdges x).potential (m : ℤ) 0) := by
  letI : Fact (1 < (p : ℕ)) := ⟨hp⟩
  let H := (barGridEdges x).potential (m : ℤ) 0
  let V := (barGridEdges x).potential 0 (m : ℤ)
  have hcomm : Commute H V := periodic_barPotentials_commute x m hh hv
  have hHV : ¬ IsOfFinOrder (H * V) :=
    periodic_barPotentials_mul_infiniteOrder hp hq x m hmp hmq
  intro hH
  obtain ⟨r, hr, hrH⟩ := hH.exists_pow_eq_one
  have hpow : (H * V) ^ r = V ^ r := by rw [hcomm.mul_pow, hrH, one_mul]
  have hV : ¬ IsOfFinOrder V :=
    infinite_of_compared_powers (a := 1) hr hHV (by simpa using hpow)
  have hpow' : IsConj ((H * V) ^ r) (V ^ r) := by
    rw [hpow]
  obtain ⟨a, ha⟩ := isConj_iff.mp
    (isConj_of_isConj_pow_of_infinite_order p.pos q.pos (H * V) V hHV hV r hr hpow')
  have hres : residues (H * V) = residues V := by
    calc
      _ = residues (a * (H * V) * a⁻¹) := (residues_conjugate a (H * V)).symm
      _ = _ := congrArg residues ha
  have hresH : residues H = (Multiplicative.ofAdd 1, 1) :=
    residues_horizontal_axis_of_modEq_one x m hmp
  have hresV : residues V = (1, Multiplicative.ofAdd 1) :=
    residues_vertical_axis_of_modEq_one x m hmq
  have he := congrArg Prod.fst hres
  simp only [map_mul, hresH, hresV, Prod.fst_mul, mul_one] at he
  exact one_ne_zero (congrArg (fun z : Multiplicative (ZMod (p : ℕ)) => z.toAdd) he)

/-- Two orthogonal bars of prime lengths do not continuously tile the free
binary shift. This uses a compact subsystem with all large common periods,
parallel row gluing, and the cyclically reduced word comparison. -/
theorem noContinuousPlanarBars_p2mProof_744cd1d1ff59 (p q : ℕ+) (hp : Nat.Prime (p : ℕ)) (hq : Nat.Prime (q : ℕ)) :
    ¬ HasContinuousTiling (palette p q) := by
  intro h
  obtain ⟨N, X, _, hclosed, hshift, hSI, hlegal, hperiods⟩ :=
    h.exists_stronglyIrreducible_periodic_subshift
  letI : Finite (TileLabel (palette p q)) := Finite.of_injective
    (fun l : TileLabel (palette p q) => (⟨l.tile, l.offset⟩ : Σ R : ↥(palette p q), Offset R.val))
    (fun _ _ h => congrArg (fun r : Σ R : ↥(palette p q), Offset R.val =>
      (⟨r.1, r.2⟩ : TileLabel (palette p q))) h)
  obtain ⟨height, _, hglue⟩ := hSI.exists_glue_parallel_rows hclosed hshift
  let m := (N + 1) * ((p : ℕ) * (q : ℕ)) + 1
  have hmpos : 0 < m := Nat.succ_pos _
  have hm : N ≤ m := by
    have hh : 0 < (p : ℕ) * (q : ℕ) := Nat.mul_pos p.pos q.pos
    have hle := Nat.le_mul_of_pos_right (n := N + 1) hh
    dsimp [m]
    omega
  have hmp : Nat.ModEq (p : ℕ) m 1 := by
    change ((N + 1) * ((p : ℕ) * (q : ℕ)) + 1) % (p : ℕ) = 1 % (p : ℕ)
    rw [show (N + 1) * ((p : ℕ) * (q : ℕ)) + 1 = (p : ℕ) * ((N + 1) * (q : ℕ)) + 1 by ring]
    exact Nat.mul_add_mod_self_left _ _ _
  have hmq : Nat.ModEq (q : ℕ) m 1 := by
    change ((N + 1) * ((p : ℕ) * (q : ℕ)) + 1) % (q : ℕ) = 1 % (q : ℕ)
    rw [show (N + 1) * ((p : ℕ) * (q : ℕ)) + 1 = (q : ℕ) * ((N + 1) * (p : ℕ)) + 1 by ring]
    exact Nat.mul_add_mod_self_left _ _ _
  obtain ⟨x₀, hx₀, hxper⟩ := hperiods m hm
  obtain ⟨y₀, hy₀, hyper⟩ := hperiods (m + 1) (hm.trans (Nat.le_succ _))
  obtain ⟨z₀, hz₀, hbottom, htop⟩ := hglue x₀ hx₀ y₀ hy₀
  let x : TilingSpace (palette p q) := ⟨x₀, hlegal hx₀⟩
  let y : TilingSpace (palette p q) := ⟨y₀, hlegal hy₀⟩
  let z : TilingSpace (palette p q) := ⟨z₀, hlegal hz₀⟩
  have hxhor : shiftTiling (![(m : ℤ), 0] : Site 2) x = x :=
    Subtype.ext (hxper _ (torusQuotient_axis_period m).1)
  have hxvert : shiftTiling (![0, (m : ℤ)] : Site 2) x = x :=
    Subtype.ext (hxper _ (torusQuotient_axis_period m).2)
  have hyhor : shiftTiling (![((m + 1 : ℕ) : ℤ), 0] : Site 2) y = y :=
    Subtype.ext (hyper _ (torusQuotient_axis_period (m + 1)).1)
  have hxrow := rowPeriodic_of_axis_period x m hxhor
  have hyrow := rowPeriodic_of_axis_period y (m + 1) hyhor
  let U := (barGridEdges x).potential (m : ℤ) 0
  let V := (barGridEdges y).potential ((m + 1 : ℕ) : ℤ) 0
  have hU : ¬ IsOfFinOrder U := horizontal_loop_infinite hp.one_lt hq.one_lt x m hmp hmq hxhor hxvert
  obtain ⟨k, hk, a, he⟩ :=
    horizontal_rows_conjugate_powers x y z m (m + 1) height hxrow hyrow hbottom htop
  change U ^ ((m + 1) * k) = a * V ^ (m * k) * a⁻¹ at he
  have hV : ¬ IsOfFinOrder V :=
    infinite_of_compared_powers (Nat.mul_pos (Nat.succ_pos m) hk) hU he
  have hconj : IsConj (V ^ (k * m)) (U ^ (k * (m + 1))) := by
    apply isConj_iff.mpr
    exact ⟨a, by simpa only [Nat.mul_comm k m, Nat.mul_comm k (m + 1)] using he.symm⟩
  obtain ⟨g, hg, hUg, _⟩ := exists_common_root_of_conjugate_adjacent_powers
    p.pos q.pos U V hU hV m k hmpos hk hconj.symm
  obtain ⟨b, hb⟩ := isConj_iff.mp hUg.symm
  have hroot : (barGridEdges x).potential (m : ℤ) 0 = b * g ^ m * b⁻¹ := hb.symm
  have ht := periodic_row_root_horizontal_power_eq_one x m hmpos hxrow hmq b g hroot
  exact hg (isOfFinOrder_iff_pow_eq_one.mpr ⟨(p : ℕ), p.pos, ht⟩)

end ContinuousRectangleTilings.BarCocycle

theorem solution : type_of% @ContinuousRectangleTilings.BarCocycle.noContinuousPlanarBars_p2mProof_744cd1d1ff59 := @ContinuousRectangleTilings.BarCocycle.noContinuousPlanarBars_p2mProof_744cd1d1ff59
