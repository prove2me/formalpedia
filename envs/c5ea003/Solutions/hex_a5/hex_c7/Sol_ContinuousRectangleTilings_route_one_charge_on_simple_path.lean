-- Prove2me | solution 1 for ContinuousRectangleTilings.route_one_charge_on_simple_path
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:06:58.527637+00:00
-- url     : https://prove2.me/submissions/22cdaf7e-2412-4daf-b338-0691f1df9f43

import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.Abel
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Init
import Definitions.hex_a9.hex_8d.Def_RectangleTilingsIncidenceRouting

/-! A single routed charge never requires more than two interfaces in
any cell. The length of the chosen path is unrestricted. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
noncomputable section

namespace ContinuousRectangleTilings

open scoped BigOperators Classical

theorem route_one_charge_on_simple_path_p2mProof_e3a5e8212da0 {V A : Type*} [Fintype V] [LinearOrder V] [AddCommGroup A]
    (G : SimpleGraph V) (start finish : V) (reach : G.Reachable start finish) (q : A) :
    ∃ f : V → V → A,
      (∀ u v, f u v ≠ 0 → u < v ∧ G.Adj u v) ∧
      (∀ u v, f u v ≠ 0 → f u v = q ∨ f u v = -q) ∧
      (∀ v, ((Finset.univ : Finset (V × V)).filter
        (fun e => f e.1 e.2 ≠ 0 ∧ (v = e.1 ∨ v = e.2))).card ≤ 2) ∧
      (∀ v, (∑ u, f u v) - (∑ u, f v u) =
        (if v = finish then q else 0) - (if v = start then q else 0)) := by
  obtain ⟨p, hp⟩ := reach.exists_isPath
  have hFirst : (p.darts.map (·.fst)).Nodup := by
    have h := hp.support_nodup
    rw [← p.map_fst_darts_append] at h
    exact (List.nodup_append.mp h).1
  have hLast : (p.darts.map (·.snd)).Nodup := by
    have h := hp.support_nodup
    rw [← p.cons_map_snd_darts] at h
    exact (List.nodup_cons.mp h).2
  let linked (u v : V) : Prop := ∃ d ∈ p.darts, d.fst = u ∧ d.snd = v
  let g (u v : V) : A := if linked u v then q else 0
  let f (u v : V) : A := if u < v then g u v - g v u else 0
  have hInjFirst {d d' : G.Dart} (hd : d ∈ p.darts) (hd' : d' ∈ p.darts) (he : d.fst = d'.fst) :
      d = d' := List.inj_on_of_nodup_map hFirst hd hd' he
  have hInjLast {d d' : G.Dart} (hd : d ∈ p.darts) (hd' : d' ∈ p.darts) (he : d.snd = d'.snd) :
      d = d' := List.inj_on_of_nodup_map hLast hd hd' he
  have hAdj {u v : V} (h : linked u v) : G.Adj u v := by
    obtain ⟨d, _, hu, hv⟩ := h
    exact hu ▸ hv ▸ d.adj
  have hDiff (u v : V) : f u v - f v u = g u v - g v u := by
    rcases lt_trichotomy u v with huv | rfl | hvu
    · simp [f, huv, not_lt_of_gt huv]
    · simp [f]
    · simp [f, hvu, not_lt_of_gt hvu, neg_sub]
  have hUsed {u v : V} (h : f u v ≠ 0) : u < v ∧ (linked u v ∨ linked v u) := by
    have huv : u < v := by
      by_contra hn
      exact h (if_neg hn)
    refine ⟨huv, ?_⟩
    by_contra! hn
    exact h (by simp [f, g, huv, hn.1, hn.2])
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro u v h
    obtain ⟨huv, hLink⟩ := hUsed h
    exact ⟨huv, hLink.elim hAdj (fun hc => (hAdj hc).symm)⟩
  · intro u v h
    obtain ⟨huv, _⟩ := hUsed h
    by_cases h₁ : linked u v <;> by_cases h₂ : linked v u <;> simp [f, g, huv, h₁, h₂] at h ⊢
  · intro v
    let a : Finset G.Dart := p.darts.toFinset.filter (fun d => d.fst = v)
    let b : Finset G.Dart := p.darts.toFinset.filter (fun d => d.snd = v)
    have ha : a.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro d hd d' hd'
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hd
      obtain ⟨h₃, h₄⟩ := Finset.mem_filter.mp hd'
      exact hInjFirst (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₃) (h₂.trans h₄.symm)
    have hb : b.card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro d hd d' hd'
      obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hd
      obtain ⟨h₃, h₄⟩ := Finset.mem_filter.mp hd'
      exact hInjLast (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₃) (h₂.trans h₄.symm)
    let key (d : G.Dart) : V × V := (min d.fst d.snd, max d.fst d.snd)
    have hSub : ((Finset.univ : Finset (V × V)).filter
        (fun e => f e.1 e.2 ≠ 0 ∧ (v = e.1 ∨ v = e.2))) ⊆ (a ∪ b).image key := by
      rintro ⟨u, w⟩ hu
      obtain ⟨_, hUsed', hv⟩ := Finset.mem_filter.mp hu
      obtain ⟨huw, hL⟩ := hUsed hUsed'
      obtain ⟨d, hd, hf, hs⟩ | ⟨d, hd, hf, hs⟩ := hL
      · refine Finset.mem_image.mpr ⟨d, ?_, ?_⟩
        · apply Finset.mem_union.mpr
          rcases hv with hv | hv
          · exact Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hf.trans hv.symm⟩)
          · exact Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hs.trans hv.symm⟩)
        · simp only [key, hf, hs, min_eq_left huw.le, max_eq_right huw.le]
      · refine Finset.mem_image.mpr ⟨d, ?_, ?_⟩
        · apply Finset.mem_union.mpr
          rcases hv with hv | hv
          · exact Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hs.trans hv.symm⟩)
          · exact Or.inl (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hd, hf.trans hv.symm⟩)
        · simp only [key, hf, hs, min_eq_right huw.le, max_eq_left huw.le]
    exact (Finset.card_le_card hSub).trans (Finset.card_image_le.trans
      ((Finset.card_union_le a b).trans (Nat.add_le_add ha hb)))
  · intro v
    rw [← Finset.sum_sub_distrib]
    simp_rw [hDiff]
    rw [Finset.sum_sub_distrib]
    let In := ∃ d ∈ p.darts, d.snd = v
    let Out := ∃ d ∈ p.darts, d.fst = v
    have hIn : (∑ u, g u v) = if In then q else 0 := by
      by_cases hi : In
      · obtain ⟨d, hd, hs⟩ := hi
        rw [if_pos ⟨d, hd, hs⟩]
        calc
          (∑ u, g u v) = g d.fst v := Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) (by
            intro u _ hne
            apply if_neg
            rintro ⟨d', hd', hf', hs'⟩
            exact hne (hf'.symm.trans (congrArg (fun x : G.Dart => x.fst) (hInjLast hd' hd (hs'.trans hs.symm)))))
          _ = q := if_pos ⟨d, hd, rfl, hs⟩
      · rw [if_neg hi]
        exact Finset.sum_eq_zero (fun _ _ => if_neg (fun ⟨d, hd, _, hs⟩ => hi ⟨d, hd, hs⟩))
    have hOut : (∑ u, g v u) = if Out then q else 0 := by
      by_cases ho : Out
      · obtain ⟨d, hd, hf⟩ := ho
        rw [if_pos ⟨d, hd, hf⟩]
        calc
          (∑ u, g v u) = g v d.snd := Finset.sum_eq_single_of_mem _ (Finset.mem_univ _) (by
            intro u _ hne
            apply if_neg
            rintro ⟨d', hd', hf', hs'⟩
            exact hne (hs'.symm.trans (congrArg (fun x : G.Dart => x.snd) (hInjFirst hd' hd (hf'.trans hf.symm)))))
          _ = q := if_pos ⟨d, hd, hf, rfl⟩
      · rw [if_neg ho]
        exact Finset.sum_eq_zero (fun _ _ => if_neg (fun ⟨d, hd, hf, _⟩ => ho ⟨d, hd, hf⟩))
    rw [hIn, hOut]
    have hSI : v ∈ p.support ↔ v = start ∨ In := by
      rw [← p.cons_map_snd_darts, List.mem_cons, List.mem_map]
    have hSO : v ∈ p.support ↔ Out ∨ v = finish := by
      rw [← p.map_fst_darts_append, List.mem_append, List.mem_singleton, List.mem_map]
    have hNoI : v = start → ¬ In := by
      rintro rfl ⟨d, hd, he⟩
      have h := hp.support_nodup
      rw [← p.cons_map_snd_darts] at h
      exact (List.nodup_cons.mp h).1 (List.mem_map.mpr ⟨d, hd, he⟩)
    have hNoO : v = finish → ¬ Out := by
      rintro rfl ⟨d, hd, he⟩
      have h := hp.support_nodup
      rw [← p.map_fst_darts_append] at h
      exact (List.nodup_append.mp h).2.2 _ (List.mem_map.mpr ⟨d, hd, he⟩) _ (List.mem_singleton_self _) rfl
    by_cases hs : v = start <;> by_cases hf : v = finish
    · simp only [if_neg (hNoI hs), if_neg (hNoO hf), if_pos hs, if_pos hf, sub_self]
    · have ho : Out := ((hSO.mp (hSI.mpr (Or.inl hs))).resolve_right hf)
      simp only [if_neg (hNoI hs), if_neg hf, if_pos ho, if_pos hs]
    · have hi : In := ((hSI.mp (hSO.mpr (Or.inr hf))).resolve_left hs)
      simp only [if_neg (hNoO hf), if_neg hs, if_pos hi, if_pos hf]
    · have hEq : In ↔ Out := by simpa only [hs, hf, false_or, or_false] using hSI.symm.trans hSO
      simp [hs, hf, hEq]

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.route_one_charge_on_simple_path_p2mProof_e3a5e8212da0 := @ContinuousRectangleTilings.route_one_charge_on_simple_path_p2mProof_e3a5e8212da0
