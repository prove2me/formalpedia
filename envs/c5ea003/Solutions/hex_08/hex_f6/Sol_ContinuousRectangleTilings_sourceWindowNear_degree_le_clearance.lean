-- Prove2me | solution 1 for ContinuousRectangleTilings.sourceWindowNear_degree_le_clearance
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:27:30.811368+00:00
-- url     : https://prove2.me/submissions/6896cdfb-c341-4ef8-ac60-6283c6e80bae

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
import Definitions.hex_89.hex_f5.Def_RectangleTilingsSourceWindowPalette
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201

/-!
# Three protected source windows

Fat disjoint primitives permit at most one close neighbor on either side
of their normal interval once their protected transverse points are close.
A finite greedy choice then needs only three candidate windows.
-/

set_option autoImplicit false
noncomputable section

namespace ContinuousRectangleTilings

variable {d : ℕ} {ι : Type*}











theorem disjoint_boxes_interval_clear_of_shared_transverse {A B : HalfOpenLatticeBox d}
    (i : Fin d) (x : Site d)
    (hA : ∀ k ≠ i, A.lower k ≤ x k ∧ x k < A.upper k)
    (hB : ∀ k ≠ i, B.lower k ≤ x k ∧ x k < B.upper k)
    (hpA : A.lower i < A.upper i) (hpB : B.lower i < B.upper i)
    (hdisj : Disjoint A.cells B.cells) :
    A.upper i ≤ B.lower i ∨ B.upper i ≤ A.lower i := by
  classical
  by_contra! h
  let y := Function.update x i (max (A.lower i) (B.lower i))
  have hyA : y ∈ A.cells := by
    intro k
    by_cases hk : k = i
    · subst k
      rw [show y i = _ from Function.update_self i _ x]
      exact ⟨le_max_left _ _, max_lt hpA h.1⟩
    · have he : y k = x k := Function.update_of_ne hk _ _
      exact he ▸ hA k hk
  have hyB : y ∈ B.cells := by
    intro k
    by_cases hk : k = i
    · subst k
      rw [show y i = _ from Function.update_self i _ x]
      exact ⟨le_max_right _ _, max_lt h.2 hpB⟩
    · have he : y k = x k := Function.update_of_ne hk _ _
      exact he ▸ hB k hk
  exact Set.disjoint_left.mp hdisj hyA hyB



























end ContinuousRectangleTilings

end

/-! A uniform source-window palette when a primitive normal side is short. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

namespace ContinuousRectangleTilings

/-- Positive integer normal widths suffice for a degree bound depending
only on the requested clearance. The transverse protected baselines
still witness a shared line through each possible conflict. -/
theorem sourceWindowNear_degree_le_clearance_p2mProof_5e029b677776 {d : ℕ} {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (B : ι → HalfOpenLatticeBox d) (normal : ι → Fin d) (baseline : ι → Site d)
    (G R : ℤ) (hR : 0 ≤ R)
    (hDisjoint : (I : Set ι).PairwiseDisjoint (fun p => (B p).cells))
    (hWidth : ∀ p ∈ I, (B p).lower (normal p) < (B p).upper (normal p))
    (hBaseline : ∀ p ∈ I, ∀ k ≠ normal p,
      (B p).lower k + R ≤ baseline p k ∧ baseline p k + R < (B p).upper k)
    (p : ι) (hp : p ∈ I) :
    (I.filter (fun q => q ≠ p ∧ sourceWindowNear G R B normal baseline p q)).card ≤ 2 * G.toNat := by
  classical
  let i := normal p
  let N := I.filter (fun q => q ≠ p ∧ sourceWindowNear G R B normal baseline p q)
  have hN (q : ι) (hq : q ∈ N) : q ∈ I ∧ q ≠ p ∧ sourceWindowNear G R B normal baseline p q :=
    Finset.mem_filter.mp hq
  have hPos (q : ι) (hq : q ∈ N) : (B q).lower i < (B q).upper i := by
    dsimp only [i]
    rw [(hN q hq).2.2.1]
    exact hWidth q (hN q hq).1
  have hP (k : Fin d) (hk : k ≠ i) : (B p).lower k ≤ baseline p k ∧ baseline p k < (B p).upper k := by
    have h := hBaseline p hp k hk
    omega
  have hTrans (q : ι) (hq : q ∈ N) (k : Fin d) (hk : k ≠ i) :
      (B q).lower k ≤ baseline p k ∧ baseline p k < (B q).upper k := by
    obtain ⟨hqI, _, he, _, hNear⟩ := hN q hq
    have hk' : k ≠ normal q := he ▸ hk
    have hBase := hBaseline q hqI k hk'
    have hClose := abs_le.mp (hNear k hk)
    omega
  have hSide (q : ι) (hq : q ∈ N) : (B q).upper i ≤ (B p).lower i ∨ (B p).upper i ≤ (B q).lower i :=
    disjoint_boxes_interval_clear_of_shared_transverse i (baseline p) (hTrans q hq) hP (hPos q hq)
      (hWidth p hp) (hDisjoint (hN q hq).1 hp (hN q hq).2.1)
  let code (q : ι) : Bool × ℤ :=
    if (B q).upper i ≤ (B p).lower i then (false, (B p).lower i - (B q).upper i)
      else (true, (B q).lower i - (B p).upper i)
  let space := (Finset.univ : Finset Bool).product (Finset.Ico (0 : ℤ) G)
  have hMap : Set.MapsTo code (N : Set ι) (space : Set (Bool × ℤ)) := by
    intro q hq
    have hNear := (hN q hq).2.2.2.1
    change ¬ ((B p).upper i + G ≤ (B q).lower i ∨ (B q).upper i + G ≤ (B p).lower i) at hNear
    change code q ∈ (Finset.univ : Finset Bool).product (Finset.Ico (0 : ℤ) G)
    refine Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_Ico]
    by_cases hqL : (B q).upper i ≤ (B p).lower i
    · simp only [code, if_pos hqL]
      omega
    · have hqR := (hSide q hq).resolve_left hqL
      simp only [code, if_neg hqL]
      omega
  have hInj : Set.InjOn code (N : Set ι) := by
    intro q hq t ht he
    by_contra hn
    have hs := disjoint_boxes_interval_clear_of_shared_transverse i (baseline p)
      (hTrans q hq) (hTrans t ht) (hPos q hq) (hPos t ht)
      (hDisjoint (hN q hq).1 (hN t ht).1 hn)
    have hpq := hPos q hq
    have hpt := hPos t ht
    by_cases hqL : (B q).upper i ≤ (B p).lower i <;> by_cases htL : (B t).upper i ≤ (B p).lower i
    · have h := congrArg Prod.snd he
      simp only [code, if_pos hqL, if_pos htL] at h
      rcases hs with hs | hs <;> omega
    · have h := congrArg Prod.fst he
      simp [code, hqL, htL] at h
    · have h := congrArg Prod.fst he
      simp [code, hqL, htL] at h
    · have h := congrArg Prod.snd he
      simp only [code, if_neg hqL, if_neg htL] at h
      rcases hs with hs | hs <;> omega
  have countSpace : space.card = 2 * G.toNat := by
    simp [space, Int.card_Ico]
  exact (Finset.card_le_card_of_injOn code hMap hInj).trans_eq countSpace

end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.sourceWindowNear_degree_le_clearance_p2mProof_5e029b677776 := @ContinuousRectangleTilings.sourceWindowNear_degree_le_clearance_p2mProof_5e029b677776
