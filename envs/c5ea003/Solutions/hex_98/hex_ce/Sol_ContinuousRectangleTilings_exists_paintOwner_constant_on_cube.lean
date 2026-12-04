-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_paintOwner_constant_on_cube
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:35:18.561704+00:00
-- url     : https://prove2.me/submissions/ee5da5ed-5e5f-4024-bb6e-70fa742d3be1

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
import Mathlib.Logic.Encodable.Pi
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Basic
import Definitions.hex_7d.hex_5e.Def_RectangleTilingsGreedyMarkers
import Definitions.hex_02.hex_3d.Def_RectangleTilingsPaintOwnership
import Definitions.hex_db.hex_43.Def_RectangleTilingsPainting
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Definitions.hex_96.hex_36.Def_RectangleTilingsLatticeMarkers
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_45.hex_7c.Def_RectangleTilingsFaceLevels

/-!
# Greedy lattice markers from finitely many proper colors

At stage k all color-k sites having no earlier marker within radius R are
added simultaneously. Properness prevents collisions within one stage.
After every color has been considered the markers are separated and
syndetic. The construction is defined on arbitrary lattice colorings.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings







theorem greedyMarkerStage_separated {d R : ℕ} {c : Site d → ℕ}
    (hc : ProperLatticeColoring R c) (k : ℕ) :
    LatticeSeparated R (greedyMarkerStage R c k) := by
  induction k with
  | zero => intro a ha; exact False.elim ha
  | succ k ih =>
      intro a ha b hb hab hclose
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact ih a ha b hb hab hclose
      · exact hb.2 a ha hclose
      · exact ha.2 b hb hclose.symm
      · exact hc a b hab hclose (ha.1.trans hb.1.symm)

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







end ContinuousRectangleTilings

set_option autoImplicit false

namespace ContinuousRectangleTilings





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





end ContinuousRectangleTilings

/-!
# Eventual shift witnesses for painted marker configurations

A bounded chart contains all markers that can cover an inner cube. By
avoiding their coordinate endpoints we find a cube with constant ownership,
where the painted configuration is a translate of the seed.
-/

set_option autoImplicit false

namespace ContinuousRectangleTilings

/-- When the marker scale is large, a cube of radius `L` with a bounded
center lies entirely in one ownership region. -/
theorem exists_paintOwner_constant_on_cube_p2mProof_eb1e36674956 {d R n : ℕ} {c : Site d → ℕ}
    (hc : ProperLatticeColoring (2 * R) c) (hn : ∀ s, c s < n) (L : ℕ)
    (hR : 2 * 5 ^ d * (2 * L + 1) + L ≤ R) :
    ∃ t : Site d, CoordinateDistLE (2 * 5 ^ d * (2 * L + 1)) t 0 ∧
      ∀ u, CoordinateDistLE L u t → paintOwner R n c u = paintOwner R n c t := by
  classical
  let room := 2 * 5 ^ d * (2 * L + 1)
  let S := room + L
  let markers := greedyMarkerStage R c n
  let centers := markerChart markers (R + S) (0 : Site d)
  let levels (i : Fin d) : Finset ℤ :=
    centers.biUnion fun s => {s i - (R : ℤ), s i + (R : ℤ)}
  have hS : S ≤ R := hR
  have hmarkerSep : LatticeSeparated R markers :=
    greedyMarkerStage_separated (fun a b hab h => hc a b hab (h.mono (by omega))) n
  have hcenter (s : Site d) (hs : s ∈ centers) : s ∈ markers ∧ CoordinateDistLE (R + S) s 0 :=
    (mem_markerChart (markers := markers) (R := R + S) (center := 0) (s := s)).mp hs
  have hcenterCard : centers.card ≤ 5 ^ d := by
    apply card_le_of_separated_in_cube (R := R) (K := 2) centers (0 : Site d)
    · intro a ha b hb hab
      exact hmarkerSep a (hcenter a ha).1 b (hcenter b hb).1 hab
    · intro a ha
      exact (hcenter a ha).2.mono (by omega)
  have hlevelCard (i : Fin d) : (levels i).card ≤ 2 * 5 ^ d := by
    have h : (levels i).card ≤ centers.card * 2 := by
      unfold levels
      apply Finset.card_biUnion_le_card_mul
      intro s _
      exact (Finset.card_insert_le _ _).trans (by simp)
    exact h.trans (by omega)
  have hchoose (i : Fin d) : ∃ z ∈ Finset.Icc (0 : ℤ) (0 + room),
      ∀ a ∈ levels i, (L : ℤ) < |z - a| := by
    apply exists_face_level (levels i) 0 room L
    exact (Nat.mul_le_mul_right (2 * L + 1) (hlevelCard i)).trans_lt (Nat.lt_succ_self room)
  choose t htrange htavoid using hchoose
  have ht : CoordinateDistLE room t 0 := by
    intro i
    have hrange := Finset.mem_Icc.mp (htrange i)
    simp only [Pi.zero_apply, sub_zero, abs_le]
    omega
  have hchart {s u : Site d} (hs : s ∈ markers) (hu : CoordinateDistLE S u 0)
      (hcover : CoordinateDistLE R s u) : s ∈ centers :=
    (mem_markerChart (markers := markers) (R := R + S) (center := 0) (s := s)).mpr
      ⟨hs, hcover.triangle hu⟩
  have hstable {s u : Site d} (hs : s ∈ centers) (hu : CoordinateDistLE L u t) :
      CoordinateDistLE R s u ↔ CoordinateDistLE R s t := by
    have hcoord (i : Fin d) : |s i - u i| ≤ (R : ℤ) ↔ |s i - t i| ≤ (R : ℤ) := by
      have hlo : s i - (R : ℤ) ∈ levels i :=
        Finset.mem_biUnion.mpr ⟨s, hs, by simp⟩
      have hhi : s i + (R : ℤ) ∈ levels i :=
        Finset.mem_biUnion.mpr ⟨s, hs, by simp⟩
      have hlo' := not_le_of_gt (htavoid i _ hlo)
      have hhi' := not_le_of_gt (htavoid i _ hhi)
      rw [abs_le] at hlo' hhi'
      have hdist := abs_le.mp (hu i)
      rw [abs_le, abs_le]
      omega
    exact ⟨fun h i => (hcoord i).mp (h i), fun h i => (hcoord i).mpr (h i)⟩
  refine ⟨t, ht, ?_⟩
  intro u hu
  have huS : CoordinateDistLE S u 0 := (hu.triangle ht).mono (by dsimp [S]; omega)
  have htS : CoordinateDistLE S t 0 := ht.mono (by dsimp [S]; omega)
  let s := paintOwner R n c t
  have hs : PaintOwns R n c t s := paintOwner_spec hc hn t
  have hsChart : s ∈ centers := hchart hs.1 htS hs.2.1
  have hown : PaintOwns R n c u s := by
    refine ⟨hs.1, (hstable hsChart hu).mpr hs.2.1, ?_⟩
    intro v hv hvu
    exact hs.2.2 v hv ((hstable (hchart hv huS hvu) hu).mp hvu)
  exact (existsUnique_paintOwner hc hn u).unique (paintOwner_spec hc hn u) hown







end ContinuousRectangleTilings

theorem solution : type_of% @ContinuousRectangleTilings.exists_paintOwner_constant_on_cube_p2mProof_eb1e36674956 := @ContinuousRectangleTilings.exists_paintOwner_constant_on_cube_p2mProof_eb1e36674956
