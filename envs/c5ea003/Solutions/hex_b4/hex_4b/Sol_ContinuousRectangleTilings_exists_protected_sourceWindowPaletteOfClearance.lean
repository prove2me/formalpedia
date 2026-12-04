-- Prove2me | solution 1 for ContinuousRectangleTilings.exists_protected_sourceWindowPaletteOfClearance
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-12-04T03:36:54.70148+00:00
-- url     : https://prove2.me/submissions/abad7302-a76f-467f-828f-fae3df940b9b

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
import Definitions.hex_db.hex_a4.Def_RectangleTilingsShortNormalSourceWindows
import Definitions.hex_31.hex_77.Def_RectangleTilingsBoxSubdivision
import Definitions.hex_bd.hex_89.Def_ContinuousRectangleTilings20261201
import Definitions.hex_22.hex_87.Def_RectangleTilingsLocallyFiniteCover
import Theorems.hex_08.hex_f6.Thm_ContinuousRectangleTilings_sourceWindowNear_degree_le_clearance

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





theorem sourceWindowsClear_comm (G : ℤ) (A B : HalfOpenLatticeBox d) :
    sourceWindowsClear G A B ↔ sourceWindowsClear G B A := by
  simp only [sourceWindowsClear, sourceIntervalClear, or_comm]









/-- If each predecessor can forbid at most one slot and there are at most
two possible predecessors, finite greedy selection avoids all conflicts. -/
theorem exists_sourceWindowChoiceOfDegree [DecidableEq ι] (degree : ℕ) (vertices : Finset ι)
    (near : ι → ι → Prop) [DecidableRel near] (conflict : ι → ι → Fin (degree + 1) → Fin (degree + 1) → Prop)
    (hdegree : ∀ p ∈ vertices, (vertices.filter (fun q => q ≠ p ∧ near p q)).card ≤ degree)
    (hnear : ∀ p ∈ vertices, ∀ q ∈ vertices, p ≠ q → ∀ a b, conflict p q a b → near p q)
    (hsymm : ∀ p q a b, conflict p q a b → conflict q p b a)
    (hone : ∀ p ∈ vertices, ∀ q ∈ vertices, p ≠ q → ∀ a b c,
      conflict p q a c → conflict p q b c → a = b) :
    ∃ choice : ι → Fin (degree + 1), ∀ p ∈ vertices, ∀ q ∈ vertices, p ≠ q →
      ¬ conflict p q (choice p) (choice q) := by
  classical
  have prove (s : Finset ι) (hsub : s ⊆ vertices) :
      ∃ choice : ι → Fin (degree + 1), ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
        ¬ conflict p q (choice p) (choice q) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert p s hp ih =>
      have hp' := hsub (Finset.mem_insert_self p s)
      have hss : s ⊆ vertices := fun _ h => hsub (Finset.mem_insert_of_mem h)
      obtain ⟨old, hold⟩ := ih hss
      have hslot : ∃ k : Fin (degree + 1), ∀ q ∈ s, ¬ conflict p q k (old q) := by
        by_contra! h
        choose q hq hbad using h
        have hmap : Set.MapsTo q (Finset.univ : Finset (Fin (degree + 1))) ↑(vertices.filter (fun t =>
            t ≠ p ∧ near p t)) := by
          intro k _
          have hne : p ≠ q k := fun he => hp (he.symm ▸ hq k)
          exact Finset.mem_filter.mpr ⟨hss (hq k), hne.symm, hnear p hp' (q k) (hss (hq k))
            hne k (old (q k)) (hbad k)⟩
        have hqi : Function.Injective q := by
          intro k l he
          have hne : p ≠ q k := fun h => hp (h.symm ▸ hq k)
          exact hone p hp' (q k) (hss (hq k)) hne k l (old (q k)) (hbad k)
            (by simpa only [he] using hbad l)
        have hc := (Finset.card_le_card_of_injOn q hmap hqi.injOn).trans (hdegree p hp')
        simp at hc
      obtain ⟨k, hk⟩ := hslot
      refine ⟨Function.update old p k, ?_⟩
      intro u hu v hv huv hbad
      rcases Finset.mem_insert.mp hu with hup | huS
      · subst u
        rcases Finset.mem_insert.mp hv with hvp | hvS
        · exact huv hvp.symm
        · apply hk v hvS
          simpa [huv.symm] using hbad
      · rcases Finset.mem_insert.mp hv with hvp | hvS
        · subst v
          apply hk u huS
          exact hsymm _ _ _ _ (by simpa [huv] using hbad)
        · have hup : u ≠ p := fun h => hp (h ▸ huS)
          have hvp : v ≠ p := fun h => hp (h ▸ hvS)
          exact hold u huS v hvS huv (by simpa [hup, hvp] using hbad)
  exact prove vertices (fun _ h => h)















private theorem disjoint_primitive_boxes_have_separating_axis
    {A B : HalfOpenLatticeBox d} (hA : ∀ i, A.lower i < A.upper i)
    (hB : ∀ i, B.lower i < B.upper i) (hdisj : Disjoint A.cells B.cells) :
    ∃ i, A.upper i ≤ B.lower i ∨ B.upper i ≤ A.lower i := by
  by_contra! h
  let y : Site d := fun i => max (A.lower i) (B.lower i)
  have hyA : y ∈ A.cells := fun i => ⟨le_max_left _ _, max_lt (hA i) (h i).1⟩
  have hyB : y ∈ B.cells := fun i => ⟨le_max_right _ _, max_lt (h i).2 (hB i)⟩
  exact Set.disjoint_left.mp hdisj hyA hyB

theorem sourceWindowProtected_clear_of_distinct_normal
    {A B V W : HalfOpenLatticeBox d} {i j : Fin d} {G : ℤ} (hG : 0 ≤ G) (hij : i ≠ j)
    (hA : ∀ k, A.lower k < A.upper k) (hB : ∀ k, B.lower k < B.upper k)
    (hdisj : Disjoint A.cells B.cells)
    (hV : sourceWindowProtected G i A V) (hW : sourceWindowProtected G j B W) :
    sourceWindowsClear G V W := by
  obtain ⟨k, hk⟩ := disjoint_primitive_boxes_have_separating_axis hA hB hdisj
  have hV' := hV k
  have hW' := hW k
  have hmargin : G ≤ (if k = i then 0 else G) + (if k = j then 0 else G) := by
    by_cases hki : k = i
    · have hkj : k ≠ j := fun he => hij (hki.symm.trans he)
      rw [if_pos hki, if_neg hkj, zero_add]
    · by_cases hkj : k = j
      · rw [if_neg hki, if_pos hkj, add_zero]
      · rw [if_neg hki, if_neg hkj]
        omega
  refine ⟨k, ?_⟩
  rcases hk with hk | hk
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)





end ContinuousRectangleTilings

end

/-! A finite protected source palette for short positive normal intervals. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
noncomputable section

namespace ContinuousRectangleTilings

variable {d : ℕ} {ι : Type*}



private theorem sourceWindow_offset_boundsN {step : ℤ} (hstep : 0 ≤ step)
    (axis k : Fin d) {n : ℕ} (c : Fin (n + 1)) :
    let a := (Pi.single axis ((c.val : ℤ) * step) : Site d) k
    0 ≤ a ∧ a ≤ (n : ℤ) * step := by
  have hc : (c.val : ℤ) ≤ n := by have h := c.isLt; omega
  by_cases hk : k = axis
  · subst k
    simpa [Pi.single_apply] using
      ⟨mul_nonneg (Int.natCast_nonneg c.val) hstep, mul_le_mul_of_nonneg_right hc hstep⟩
  · simp [hk, mul_nonneg (Int.natCast_nonneg n) hstep]

theorem sourceWindowCandidateN_normal_eq (W : HalfOpenLatticeBox d)
    (axis normal : Fin d) (hne : axis ≠ normal) (step : ℤ) {n : ℕ} (c : Fin n) :
    (sourceWindowCandidateN W axis step c).lower normal = W.lower normal ∧
    (sourceWindowCandidateN W axis step c).upper normal = W.upper normal := by
  simp [sourceWindowCandidateN, HalfOpenLatticeBox.translate, hne.symm]



/-- The number of windows depends on the clearance and never on the number or length of the source primitives. -/
theorem exists_protected_sourceWindowPaletteOfClearance_p2mProof_f5931a73cb1f [DecidableEq ι]
    (vertices : Finset ι) (B W : ι → HalfOpenLatticeBox d)
    (normal axis : ι → Fin d) (baseline : ι → Site d)
    (G R step size slack : ℤ)
    (hG : 0 ≤ G) (hsize : 0 ≤ size) (hslack : 0 ≤ slack)
    (hstep : 2 * (size + G + slack) < step)
    (hR : ((2 * G.toNat : ℕ) : ℤ) * step + size + G + 2 * slack ≤ R)
    (hdisj : (vertices : Set ι).PairwiseDisjoint (fun p => (B p).cells))
    (hPos : ∀ p ∈ vertices, (B p).lower (normal p) < (B p).upper (normal p))
    (hbaseline : ∀ p ∈ vertices, ∀ k ≠ normal p,
      (B p).lower k + R ≤ baseline p k ∧ baseline p k + R < (B p).upper k)
    (haxis : ∀ p ∈ vertices, axis p ≠ normal p)
    (hnormal : ∀ p ∈ vertices,
      (B p).lower (normal p) ≤ (W p).lower (normal p) ∧
      (W p).upper (normal p) ≤ (B p).upper (normal p))
    (henvelope : ∀ p ∈ vertices, ∀ k ≠ normal p,
      baseline p k - slack ≤ (W p).lower k ∧
      (W p).upper k ≤ baseline p k + size + slack ∧
      (W p).upper k - (W p).lower k ≤ size) :
    ∃ choice : ι → Fin (2 * G.toNat + 1),
      (∀ p ∈ vertices, sourceWindowProtected G (normal p) (B p)
        (sourceWindowCandidateN (W p) (axis p) step (choice p))) ∧
      (∀ p ∈ vertices, ∀ q ∈ vertices, p ≠ q → sourceWindowsClear G
        (sourceWindowCandidateN (W p) (axis p) step (choice p))
        (sourceWindowCandidateN (W q) (axis q) step (choice q))) := by
  classical
  let cand (p : ι) (c : Fin (2 * G.toNat + 1)) := sourceWindowCandidateN (W p) (axis p) step c
  let near := sourceWindowNear G R B normal baseline
  let conflict (p q : ι) (c e : Fin (2 * G.toNat + 1)) := ¬ sourceWindowsClear G (cand p c) (cand q e)
  have hstep0 : 0 < step := by omega
  have hShiftNonneg : (0 : ℤ) ≤ ((2 * G.toNat : ℕ) : ℤ) * step :=
    mul_nonneg (Int.natCast_nonneg _) hstep0.le
  have hR0 : 0 ≤ R := by omega
  have hBpos (p : ι) (hp : p ∈ vertices) (k : Fin d) : (B p).lower k < (B p).upper k := by
    by_cases hk : k = normal p
    · subst k
      exact hPos p hp
    · have h := hbaseline p hp k hk
      omega
  have henv (p : ι) (hp : p ∈ vertices) (c : Fin (2 * G.toNat + 1)) (k : Fin d) (hk : k ≠ normal p) :
      baseline p k - slack ≤ (cand p c).lower k ∧
        (cand p c).upper k ≤ baseline p k + size + slack + ((2 * G.toNat : ℕ) : ℤ) * step := by
    obtain ⟨hl, hu, _⟩ := henvelope p hp k hk
    obtain ⟨hd0, hd⟩ := sourceWindow_offset_boundsN hstep0.le (axis p) k c
    change baseline p k - slack ≤ (Pi.single (axis p) ((c.val : ℤ) * step) : Site d) k + (W p).lower k ∧
      (Pi.single (axis p) ((c.val : ℤ) * step) : Site d) k + (W p).upper k ≤
        baseline p k + size + slack + ((2 * G.toNat : ℕ) : ℤ) * step
    constructor <;> omega
  have hprotected (p : ι) (hp : p ∈ vertices) (c : Fin (2 * G.toNat + 1)) :
      sourceWindowProtected G (normal p) (B p) (cand p c) := by
    intro k
    by_cases hk : k = normal p
    · subst k
      obtain ⟨hlo, hhi⟩ := sourceWindowCandidateN_normal_eq (W p) (axis p) (normal p) (haxis p hp) step c
      change (B p).lower (normal p) + (if normal p = normal p then 0 else G) ≤
          (sourceWindowCandidateN (W p) (axis p) step c).lower (normal p) ∧
        (sourceWindowCandidateN (W p) (axis p) step c).upper (normal p) +
          (if normal p = normal p then 0 else G) ≤ (B p).upper (normal p)
      simpa [hlo, hhi] using hnormal p hp
    · rw [if_neg hk]
      obtain ⟨hl, hu⟩ := hbaseline p hp k hk
      obtain ⟨hl', hu'⟩ := henv p hp c k hk
      constructor <;> omega
  have hnear (p : ι) (hp : p ∈ vertices) (q : ι) (hq : q ∈ vertices) (hpq : p ≠ q)
      (c e : Fin (2 * G.toNat + 1)) (hc : conflict p q c e) : near p q := by
    have hnorm : normal p = normal q := by
      by_contra hne
      exact hc (sourceWindowProtected_clear_of_distinct_normal hG hne
        (hBpos p hp) (hBpos q hq) (hdisj hp hq hpq) (hprotected p hp c) (hprotected q hq e))
    refine ⟨hnorm, ?_, ?_⟩
    · intro hnormalClear
      apply hc
      refine ⟨normal p, ?_⟩
      have hp' := hprotected p hp c (normal p)
      have hq' := hprotected q hq e (normal p)
      simp only [if_pos hnorm, add_zero] at hq'
      rcases hnormalClear with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · intro k hk
      have hk' : k ≠ normal q := hnorm ▸ hk
      obtain ⟨hlp, hup⟩ := henv p hp c k hk
      obtain ⟨hlq, huq⟩ := henv q hq e k hk'
      have hcl : ¬ sourceIntervalClear G (cand p c) (cand q e) k := fun h => hc ⟨k, h⟩
      unfold sourceIntervalClear at hcl
      rw [abs_le]
      constructor <;> omega
  have hone (p : ι) (hp : p ∈ vertices) (q : ι) (hq : q ∈ vertices) (hpq : p ≠ q)
      (c c' e : Fin (2 * G.toNat + 1)) (hc : conflict p q c e) (hc' : conflict p q c' e) : c = c' := by
    have hnorm := (hnear p hp q hq hpq c e hc).1
    let k := axis p
    have hk : k ≠ normal p := haxis p hp
    have hk' : k ≠ normal q := hnorm ▸ hk
    have hpwidth := (henvelope p hp k hk).2.2
    have hqwidth : (cand q e).upper k - (cand q e).lower k ≤ size := by
      have h := (henvelope q hq k hk').2.2
      change (Pi.single (axis q) ((e.val : ℤ) * step) : Site d) k + (W q).upper k -
        ((Pi.single (axis q) ((e.val : ℤ) * step) : Site d) k + (W q).lower k) ≤ size
      omega
    have hlo (s : Fin (2 * G.toNat + 1)) : (cand p s).lower k = (s.val : ℤ) * step + (W p).lower k := by
      simp [cand, sourceWindowCandidateN, HalfOpenLatticeBox.translate, k]
    have hhi (s : Fin (2 * G.toNat + 1)) : (cand p s).upper k = (s.val : ℤ) * step + (W p).upper k := by
      simp [cand, sourceWindowCandidateN, HalfOpenLatticeBox.translate, k]
    have hcb : ¬ sourceIntervalClear G (cand p c) (cand q e) k := fun h => hc ⟨k, h⟩
    have hcb' : ¬ sourceIntervalClear G (cand p c') (cand q e) k := fun h => hc' ⟨k, h⟩
    have hlimit (s t : Fin (2 * G.toNat + 1)) (hst : s.val < t.val)
        (hs : ¬ sourceIntervalClear G (cand p s) (cand q e) k)
        (ht : ¬ sourceIntervalClear G (cand p t) (cand q e) k) : False := by
      have hmul := mul_le_mul_of_nonneg_right (show (s.val : ℤ) + 1 ≤ t.val by omega) hstep0.le
      rw [add_mul, one_mul] at hmul
      unfold sourceIntervalClear at hs ht
      rw [hhi s, hlo s] at hs
      rw [hhi t, hlo t] at ht
      omega
    rcases lt_trichotomy c.val c'.val with hlt | he | hgt
    · exact (hlimit c c' hlt hcb hcb').elim
    · exact Fin.ext he
    · exact (hlimit c' c hgt hcb' hcb).elim
  have hsymmetric (p q : ι) (c e : Fin (2 * G.toNat + 1)) (h : conflict p q c e) : conflict q p e c :=
    fun h' => h ((sourceWindowsClear_comm G _ _).mp h')
  obtain ⟨choice, hchoice⟩ := exists_sourceWindowChoiceOfDegree (2 * G.toNat) vertices near conflict
    (sourceWindowNear_degree_le_clearance vertices B normal baseline G R hR0 hdisj hPos hbaseline)
    hnear hsymmetric hone
  exact ⟨choice, fun p hp => hprotected p hp (choice p),
    fun p hp q hq hpq => not_not.mp (hchoice p hp q hq hpq)⟩


end ContinuousRectangleTilings

end

theorem solution : type_of% @ContinuousRectangleTilings.exists_protected_sourceWindowPaletteOfClearance_p2mProof_f5931a73cb1f := @ContinuousRectangleTilings.exists_protected_sourceWindowPaletteOfClearance_p2mProof_f5931a73cb1f
