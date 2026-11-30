-- Prove2me | solution 1 for KServer.lamPot_gamPot_le_of_pointwise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-08-31T17:30:44.025865+00:00
-- url     : https://prove2.me/submissions/a5d2d476-3f6a-40b9-9406-48494e6dd4dd

import Mathlib
import Definitions.hex_6d.hex_48.Def_KServer_workfunctionU
import Definitions.hex_96.hex_f4.Def_KServer_lazy_potential
import Theorems.hex_40.hex_1a.Thm_KServer_shadow_eq_pinned
import Theorems.hex_26.hex_5d.Thm_KServer_workFnU_perm
import Theorems.hex_8f.hex_6f.Thm_KServer_workFnU_quasiconvex
import Theorems.hex_6c.hex_e1.Thm_KServer_workFn_rec_le
import Theorems.hex_39.hex_5e.Thm_KServer_workFn_rec_ge
import Theorems.hex_89.hex_26.Thm_KServer_workFn_covered
import Theorems.hex_1b.hex_6d.Thm_KServer_workFn_mono
import Theorems.hex_1d.hex_f0.Thm_KServer_workFn_approx_offlineCost

open KServer

private theorem wfU_le {k : ℕ} {M : Type} [MetricSpace M] (C₀ : Config k M) (σ : List M)
    (X : Config k M) (π : Equiv.Perm (Fin k)) :
    workFnU C₀ σ X ≤ workFn C₀ σ (X ∘ π) :=
  ciInf_le (Finite.bddBelow_range _) π

private theorem wfU_exists {k : ℕ} {M : Type} [MetricSpace M] (C₀ : Config k M) (σ : List M)
    (X : Config k M) : ∃ π : Equiv.Perm (Fin k), workFn C₀ σ (X ∘ π) = workFnU C₀ σ X :=
  exists_eq_ciInf_of_finite

private theorem wfU_self {k : ℕ} {M : Type} [MetricSpace M] (C₀ : Config k M) (σ : List M)
    (X : Config k M) : workFnU C₀ σ X ≤ workFn C₀ σ X := by
  simpa using wfU_le C₀ σ X 1

private theorem mc_perm {k : ℕ} {M : Type} [MetricSpace M] (Y Z : Config k M)
    (π : Equiv.Perm (Fin k)) :
    moveCost (Y ∘ (π : Equiv.Perm (Fin k))) (Z ∘ (π : Equiv.Perm (Fin k))) = moveCost Y Z := by
  unfold moveCost
  exact Fintype.sum_equiv π (fun i => dist (Y (π i)) (Z (π i))) (fun j => dist (Y j) (Z j))
    (fun i => rfl)

private theorem sum_perm {k : ℕ} {M : Type} [MetricSpace M] (v : M) (Y : Config k M)
    (π : Equiv.Perm (Fin k)) : ∑ i, dist v (Y (π i)) = ∑ i, dist v (Y i) :=
  Fintype.sum_equiv π (fun i => dist v (Y (π i))) (fun i => dist v (Y i)) (fun i => rfl)

/-- The distance between the endpoints of a walk is at most its length. -/
private theorem dist_telescope {M : Type} [MetricSpace M] (f : ℕ → M) (n : ℕ) :
    dist (f 0) (f n) ≤ ∑ j ∈ Finset.range n, dist (f j) (f (j + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ]
      have := dist_triangle (f 0) (f n) (f (n + 1))
      linarith

/-- The work function grows at unit rate away from the initial configuration: measured from
any base point, the target's total distance is paid for. -/
private theorem wfU_lower (k : ℕ) (hk : 1 ≤ k) (M : Type) [MetricSpace M]
    (C₀ : Config k M) (σ : List M) (v : M) (X : Config k M) :
    (∑ i, dist v (X i)) - (∑ i, dist v (C₀ i)) ≤ workFnU C₀ σ X := by
  classical
  obtain ⟨π, hπ⟩ := wfU_exists C₀ σ X
  rw [← hπ, ← sum_perm v X π]
  set Y : Config k M := X ∘ (π : Equiv.Perm (Fin k)) with hY
  show (∑ i, dist v (Y i)) - (∑ i, dist v (C₀ i)) ≤ workFn C₀ σ Y
  have hbdd : BddBelow {c : ℝ | ∃ S : ℕ → Config k M, ServesFrom C₀ σ S ∧
      c = (∑ j ∈ Finset.range σ.length, moveCost (S j) (S (j + 1)))
          + moveCost (S σ.length) Y} := by
    refine ⟨0, ?_⟩
    rintro c ⟨S, -, rfl⟩
    have h1 : (0:ℝ) ≤ ∑ j ∈ Finset.range σ.length, moveCost (S j) (S (j + 1)) :=
      Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => dist_nonneg
    have h2 : (0:ℝ) ≤ moveCost (S σ.length) Y := Finset.sum_nonneg fun i _ => dist_nonneg
    linarith
  have hne : {c : ℝ | ∃ S : ℕ → Config k M, ServesFrom C₀ σ S ∧
      c = (∑ j ∈ Finset.range σ.length, moveCost (S j) (S (j + 1)))
          + moveCost (S σ.length) Y}.Nonempty := by
    have hk0 : (0 : ℕ) < k := hk
    refine ⟨_, ⟨fun j => if j = 0 then C₀ else fun _ => σ.getD (j - 1) (C₀ ⟨0, hk0⟩),
      ⟨by simp, ?_⟩, rfl⟩⟩
    intro j
    refine ⟨⟨0, hk0⟩, ?_⟩
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [List.getD_eq_getElem σ _ j.2]
    simp
  refine le_csInf hne ?_
  rintro c ⟨S, hS, rfl⟩
  have hcost : ∑ i, dist (C₀ i) (S σ.length i)
      ≤ ∑ j ∈ Finset.range σ.length, moveCost (S j) (S (j + 1)) := by
    have hswap : ∑ j ∈ Finset.range σ.length, moveCost (S j) (S (j + 1))
        = ∑ i, ∑ j ∈ Finset.range σ.length, dist (S j i) (S (j + 1) i) := by
      unfold moveCost
      exact Finset.sum_comm
    rw [hswap]
    refine Finset.sum_le_sum fun i _ => ?_
    have := dist_telescope (fun j => S j i) σ.length
    rw [hS.1] at this
    exact this
  have hfin : ∑ i, dist (C₀ i) (Y i)
      ≤ (∑ i, dist (C₀ i) (S σ.length i)) + moveCost (S σ.length) Y := by
    unfold moveCost
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => dist_triangle _ _ _
  have hbase : (∑ i, dist v (Y i)) - (∑ i, dist v (C₀ i)) ≤ ∑ i, dist (C₀ i) (Y i) := by
    have : ∀ i : Fin k, dist v (Y i) - dist v (C₀ i) ≤ dist (C₀ i) (Y i) := by
      intro i
      have := dist_triangle v (C₀ i) (Y i)
      linarith
    calc (∑ i, dist v (Y i)) - (∑ i, dist v (C₀ i))
        = ∑ i, (dist v (Y i) - dist v (C₀ i)) := by rw [Finset.sum_sub_distrib]
      _ ≤ ∑ i, dist (C₀ i) (Y i) := Finset.sum_le_sum fun i _ => this i
  linarith

private theorem update_comp {k : ℕ} {M : Type} (X : Config k M) (i : Fin k) (r : M)
    (π : Equiv.Perm (Fin k)) :
    (Function.update X i r) ∘ (π : Equiv.Perm (Fin k))
      = Function.update (X ∘ (π : Equiv.Perm (Fin k))) (π.symm i) r := by
  classical
  funext l
  by_cases h : l = π.symm i
  · subst h
    rw [Function.comp_apply, Equiv.apply_symm_apply, Function.update_self,
      Function.update_self]
  · have h2 : (π : Equiv.Perm (Fin k)) l ≠ i := by
      intro hc; exact h (by rw [← hc]; simp)
    simp [Function.update_of_ne h, Function.update_of_ne h2]

private theorem wfU_rec_le (k : ℕ) (hk : 1 ≤ k) (M : Type) [MetricSpace M]
    (C₀ : Config k M) (σ : List M) (r : M) (X : Config k M) (i : Fin k) :
    workFnU C₀ (σ ++ [r]) X ≤ workFnU C₀ σ (Function.update X i r) + dist r (X i) := by
  obtain ⟨π, hπ⟩ := wfU_exists C₀ σ (Function.update X i r)
  have h1 := wfU_le C₀ (σ ++ [r]) X π
  have h2 := workFn_rec_le k hk M C₀ σ r (X ∘ (π : Equiv.Perm (Fin k))) (π.symm i)
  rw [← update_comp X i r π] at h2
  have h3 : (X ∘ (π : Equiv.Perm (Fin k))) (π.symm i) = X i := by simp
  rw [h3, hπ] at h2
  linarith

private theorem wfU_rec_ge (k : ℕ) (hk : 1 ≤ k) (M : Type) [MetricSpace M]
    (C₀ : Config k M) (σ : List M) (r : M) (X : Config k M) :
    ∃ i : Fin k, workFnU C₀ σ (Function.update X i r) + dist r (X i)
      ≤ workFnU C₀ (σ ++ [r]) X := by
  obtain ⟨π, hπ⟩ := wfU_exists C₀ (σ ++ [r]) X
  obtain ⟨i', hi'⟩ := workFn_rec_ge k hk M C₀ σ r (X ∘ (π : Equiv.Perm (Fin k)))
  refine ⟨π i', ?_⟩
  have hup : Function.update (X ∘ (π : Equiv.Perm (Fin k))) i' r
      = (Function.update X (π i') r) ∘ (π : Equiv.Perm (Fin k)) := by
    rw [update_comp X (π i') r π]; simp
  rw [hup] at hi'
  have h1 := wfU_le C₀ σ (Function.update X (π i') r) π
  have h2 : (X ∘ (π : Equiv.Perm (Fin k))) i' = X (π i') := rfl
  rw [h2, hπ] at hi'
  linarith

private theorem wfU_covered (k : ℕ) (hk : 1 ≤ k) (M : Type) [MetricSpace M]
    (C₀ : Config k M) (σ : List M) (r : M) (X : Config k M) (hX : ∃ i, X i = r) :
    workFnU C₀ (σ ++ [r]) X = workFnU C₀ σ X := by
  unfold workFnU
  refine iInf_congr fun π => ?_
  refine workFn_covered k hk M C₀ σ r (X ∘ π) ?_
  obtain ⟨i, hi⟩ := hX
  exact ⟨π.symm i, by simpa using hi⟩

private theorem wfU_mono (k : ℕ) (hk : 1 ≤ k) (M : Type) [MetricSpace M]
    (C₀ : Config k M) (σ : List M) (r : M) (X : Config k M) :
    workFnU C₀ σ X ≤ workFnU C₀ (σ ++ [r]) X := by
  obtain ⟨π, hπ⟩ := wfU_exists C₀ (σ ++ [r]) X
  rw [← hπ]
  exact le_trans (wfU_le C₀ σ X π) (workFn_mono k hk M C₀ σ r (X ∘ π))

/-- One step of the recurrence, expressed purely in the new work function. -/
private theorem wfU_step_self (k : ℕ) (hk : 1 ≤ k) (M : Type) [MetricSpace M]
    (C₀ : Config k M) (σ : List M) (r : M) (U : Config k M) :
    ∃ i : Fin k, workFnU C₀ (σ ++ [r]) U
      = workFnU C₀ (σ ++ [r]) (Function.update U i r) + dist r (U i) := by
  classical
  obtain ⟨i, hi⟩ := wfU_rec_ge k hk M C₀ σ r U
  refine ⟨i, le_antisymm ?_ ?_⟩
  · have hcov : ∃ l, (Function.update U i r) l = r := ⟨i, Function.update_self _ _ _⟩
    have hc := wfU_covered k hk M C₀ σ r (Function.update U i r) hcov
    have := wfU_rec_le k hk M C₀ σ r U i
    rw [← hc] at this
    exact this
  · have hcov : ∃ l, (Function.update U i r) l = r := ⟨i, Function.update_self _ _ _⟩
    have hc := wfU_covered k hk M C₀ σ r (Function.update U i r) hcov
    rw [hc]
    exact hi

private theorem sum_diff_single {k : ℕ} (F G : Fin k → ℝ) (p : Fin k)
    (h : ∀ i, i ≠ p → F i = G i) : ∑ i, F i - ∑ i, G i = F p - G p := by
  classical
  rw [← Finset.add_sum_erase _ F (Finset.mem_univ p),
    ← Finset.add_sum_erase _ G (Finset.mem_univ p),
    Finset.sum_congr rfl (fun i hi => h i (Finset.ne_of_mem_erase hi))]
  ring

/-- The approximate duality property: an `ε`-minimiser of `w - d(r^k, ·)` is an
`ε`-minimiser for the new work function and an `ε`-maximiser of the increment. -/
private theorem wfU_duality_approx (k : ℕ) (hk : 1 ≤ k) (M : Type) [MetricSpace M]
    (C₀ : Config k M) (σ : List M) (r : M) (A : Config k M) (ε : ℝ)
    (hA : ∀ X : Config k M, workFnU C₀ σ A - ∑ i, dist r (A i)
      ≤ workFnU C₀ σ X - ∑ i, dist r (X i) + ε) :
    (∀ X : Config k M, workFnU C₀ (σ ++ [r]) A - ∑ i, dist r (A i)
        ≤ workFnU C₀ (σ ++ [r]) X - ∑ i, dist r (X i) + ε) ∧
    (∀ X : Config k M, workFnU C₀ (σ ++ [r]) X - workFnU C₀ σ X
        ≤ workFnU C₀ (σ ++ [r]) A - workFnU C₀ σ A + ε) := by
  classical
  set D : Config k M → ℝ := fun V => ∑ i, dist r (V i) with hDdef
  set g : Config k M → ℝ := fun V => workFnU C₀ σ V - D V with hgdef
  have hgA : ∀ X : Config k M, g A ≤ g X + ε := hA
  have hDupd : ∀ (V : Config k M) (m : Fin k) (u : M),
      D (Function.update V m u) = D V - dist r (V m) + dist r u := by
    intro V m u
    have h := sum_diff_single (fun i => dist r (Function.update V m u i))
      (fun i => dist r (V i)) m (fun i hi => by
        show dist r (Function.update V m u i) = dist r (V i)
        rw [Function.update_of_ne hi])
    simp only [Function.update_self] at h
    rw [hDdef]
    linarith
  have hDperm : ∀ (V : Config k M) (π : Equiv.Perm (Fin k)),
      D (V ∘ (π : Equiv.Perm (Fin k))) = D V := by
    intro V π
    rw [hDdef]
    exact Fintype.sum_equiv π (fun i => dist r (V (π i))) (fun i => dist r (V i))
      (fun i => rfl)
  have hup : ∀ (V : Config k M) (l : Fin k),
      workFnU C₀ (σ ++ [r]) V - D V ≤ g (Function.update V l r) := by
    intro V l
    have h := wfU_rec_le k hk M C₀ σ r V l
    have hd := hDupd V l r
    rw [hgdef]; simp only []; rw [hd]
    simp only [dist_self, add_zero]
    linarith
  have hlow : ∀ V : Config k M, ∃ l : Fin k,
      g (Function.update V l r) ≤ workFnU C₀ (σ ++ [r]) V - D V := by
    intro V
    obtain ⟨l, hl⟩ := wfU_rec_ge k hk M C₀ σ r V
    refine ⟨l, ?_⟩
    have hd := hDupd V l r
    rw [hgdef]; simp only []; rw [hd]
    simp only [dist_self, add_zero]
    linarith
  have hkey : ∀ (P Q : Config k M) (m : Fin k), Q m = r →
      ∃ l : Fin k, g (Function.update P l r) + g A ≤ g Q + g P + ε := by
    intro P Q m hQm
    obtain ⟨π, hπ⟩ := workFnU_quasiconvex k hk M C₀ σ Q P
    refine ⟨π m, ?_⟩
    set s : Finset (Fin k) := Finset.univ.erase m with hsdef
    have hmem : ∀ l : Fin k, (l ∈ s) ↔ l ≠ m := by
      intro l; rw [hsdef]; simp [Finset.mem_erase]
    have hZ : (fun l => if l ∈ s then Q l else P (π l))
        = Function.update Q m (P (π m)) := by
      funext l
      show (if l ∈ s then Q l else P (π l)) = Function.update Q m (P (π m)) l
      by_cases hl : l = m
      · rw [hl, if_neg (by simp [hmem]), Function.update_self]
      · rw [if_pos ((hmem l).mpr hl), Function.update_of_ne hl]
    have hW : (fun l => if l ∈ s then P (π l) else Q l)
        = (Function.update P (π m) r) ∘ (π : Equiv.Perm (Fin k)) := by
      funext l
      show (if l ∈ s then P (π l) else Q l) = Function.update P (π m) r (π l)
      by_cases hl : l = m
      · rw [hl, if_neg (by simp [hmem]), Function.update_self, hQm]
      · have hne : (π : Equiv.Perm (Fin k)) l ≠ π m := fun hc => hl (π.injective hc)
        rw [if_pos ((hmem l).mpr hl), Function.update_of_ne hne]
    have hq := hπ s
    rw [hZ, hW, workFnU_perm k M C₀ σ (Function.update P (π m) r) π] at hq
    have hDZ := hDupd Q m (P (π m))
    have hDW := hDupd P (π m) r
    have hgZ := hgA (Function.update Q m (P (π m)))
    rw [hgdef] at hgZ ⊢
    simp only [] at hgZ ⊢
    rw [hDZ, hDW, hQm] at *
    simp only [dist_self, sub_zero, add_zero] at *
    linarith
  constructor
  · intro X
    obtain ⟨l₀, hl₀⟩ := hlow X
    obtain ⟨l, hl⟩ := hkey A (Function.update X l₀ r) l₀ (Function.update_self _ _ _)
    have h1 := hup A l
    simp only [hgdef, hDdef] at hl h1 hl₀
    linarith
  · intro X
    obtain ⟨m₀, hm₀⟩ := hlow A
    obtain ⟨l, hl⟩ := hkey X (Function.update A m₀ r) m₀ (Function.update_self _ _ _)
    have h1 := hup X l
    simp only [hgdef, hDdef] at hl h1 hm₀
    linarith


/-! ### Boundedness of the suprema -/

section Bnd
variable {M : Type} [MetricSpace M] (C₀ : Config 3 M) (σ : List M)

private theorem sum3' (x : M) (A : Config 3 M) :
    (∑ i, dist x (A i)) = dist x (A 0) + dist x (A 1) + dist x (A 2) :=
  Fin.sum_univ_three _

private theorem lower3 (x e e' : M) :
    dist x e + dist x e' - (∑ i, dist x (C₀ i)) ≤ workFnU C₀ σ ![x, e, e'] := by
  have h := wfU_lower 3 (by norm_num) M C₀ σ x ![x, e, e']
  rw [sum3'] at h
  have h0 : dist x ((![x, e, e'] : Config 3 M) 0) = 0 := dist_self x
  have e1 : (![x, e, e'] : Config 3 M) 1 = e := rfl
  have e2 : (![x, e, e'] : Config 3 M) 2 = e' := rfl
  rw [h0, e1, e2] at h
  linarith

private theorem bdd2 (x y : M) : BddAbove (Set.range fun q : M × M =>
    dist y q.1 + dist y q.2 - workFnU C₀ σ ![x, q.1, q.2]) := by
  refine ⟨2 * dist y x + ∑ i, dist x (C₀ i), ?_⟩
  rintro t ⟨⟨e, e'⟩, rfl⟩
  have h := lower3 C₀ σ x e e'
  have t1 : dist y e ≤ dist y x + dist x e := dist_triangle _ _ _
  have t2 : dist y e' ≤ dist y x + dist x e' := dist_triangle _ _ _
  simp only []
  linarith

private theorem shadow2_le (x y : M) :
    shadow₂ C₀ σ x y ≤ 2 * dist y x + ∑ i, dist x (C₀ i) := by
  refine csSup_le ⟨_, ⟨(x, x), rfl⟩⟩ ?_
  rintro t ⟨⟨e, e'⟩, rfl⟩
  have h := lower3 C₀ σ x e e'
  have t1 : dist y e ≤ dist y x + dist x e := dist_triangle _ _ _
  have t2 : dist y e' ≤ dist y x + dist x e' := dist_triangle _ _ _
  simp only []
  linarith

private theorem bddD (x : M) : BddAbove (Set.range fun t : M × M × M =>
    shadow₂ C₀ σ x t.1 + dist t.2.1 t.2.2
      - workFnU C₀ σ ![x, t.1, t.2.1] - workFnU C₀ σ ![x, t.1, t.2.2]) := by
  refine ⟨3 * ∑ i, dist x (C₀ i), ?_⟩
  rintro t ⟨⟨p, d, d'⟩, rfl⟩
  have hs := shadow2_le C₀ σ x p
  have h1 := lower3 C₀ σ x p d
  have h2 := lower3 C₀ σ x p d'
  have t1 : dist d d' ≤ dist d x + dist x d' := dist_triangle _ _ _
  have e1 : dist d x = dist x d := dist_comm _ _
  have e2 : dist p x = dist x p := dist_comm _ _
  simp only []
  linarith

end Bnd

/-- Extract an `ε`-witness from a supremum. -/
private theorem sup_witness {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S)
    (ε : ℝ) (hε : 0 < ε) : ∃ t ∈ S, sSup S ≤ t + ε := by
  obtain ⟨t, htS, ht⟩ := exists_lt_of_lt_csSup hne (show sSup S - ε < sSup S by linarith)
  exact ⟨t, htS, by linarith⟩

section Bnd2
variable {M : Type} [MetricSpace M] (C₀ : Config 3 M) (σ : List M)

private theorem bddLam (x : M) : BddAbove (Set.range fun t : M × M × M × M =>
    -dist x t.1 + shadow₂ C₀ σ x t.1 - dist x t.2.1 + shadow₂ C₀ σ x t.2.1
      - workFnU C₀ σ ![x, t.1, t.2.1]
      + dist t.2.2.1 t.2.2.2 - workFnU C₀ σ ![x, t.2.2.1, t.2.2.2]) := by
  refine ⟨4 * ∑ i, dist x (C₀ i), ?_⟩
  rintro t ⟨⟨p, q, e, e'⟩, rfl⟩
  have hp := shadow2_le C₀ σ x p
  have hq := shadow2_le C₀ σ x q
  have h1 := lower3 C₀ σ x p q
  have h2 := lower3 C₀ σ x e e'
  have t1 : dist e e' ≤ dist e x + dist x e' := dist_triangle _ _ _
  have ep : dist p x = dist x p := dist_comm _ _
  have eq' : dist q x = dist x q := dist_comm _ _
  have ee : dist e x = dist x e := dist_comm _ _
  simp only []
  linarith

private theorem bddGam (x : M) : BddAbove (Set.range fun t : M × M × M × M × M =>
    -dist x t.1 + shadow₂ C₀ σ x t.1 + dist x t.2.1
      + dist t.2.2.1 t.2.2.2.1
      - workFnU C₀ σ ![x, t.2.1, t.2.2.1] - workFnU C₀ σ ![x, t.2.1, t.2.2.2.1]
      + dist t.2.1 t.2.2.2.2 - workFnU C₀ σ ![x, t.1, t.2.2.2.2]) := by
  refine ⟨4 * ∑ i, dist x (C₀ i), ?_⟩
  rintro t ⟨⟨p, q, d, d', f⟩, rfl⟩
  have hp := shadow2_le C₀ σ x p
  have h1 := lower3 C₀ σ x q d
  have h2 := lower3 C₀ σ x q d'
  have h3 := lower3 C₀ σ x p f
  have t1 : dist d d' ≤ dist d x + dist x d' := dist_triangle _ _ _
  have t2 : dist q f ≤ dist q x + dist x f := dist_triangle _ _ _
  have ep : dist p x = dist x p := dist_comm _ _
  have ed : dist d x = dist x d := dist_comm _ _
  have eq' : dist q x = dist x q := dist_comm _ _
  simp only []
  linarith

end Bnd2

/-- **From pointwise bounds to bounds on the auxiliary potentials.** -/
theorem solution (M : Type) [MetricSpace M] (C₀ : Config 3 M) (σ : List M) (r : M) (B : ℝ)
    (hlam : ∀ p q b b' c c' e e' : M,
      (-dist r p + (dist p b + dist p b' - workFnU C₀ σ ![r, b, b']))
        + (-dist r q + (dist q c + dist q c' - workFnU C₀ σ ![r, c, c']))
        - workFnU C₀ σ ![r, p, q] + dist e e' - workFnU C₀ σ ![r, e, e'] ≤ B)
    (hgam : ∀ p q d d' f b b' : M,
      (-dist r p + (dist p b + dist p b' - workFnU C₀ σ ![r, b, b']))
        + dist r q + dist d d' - workFnU C₀ σ ![r, q, d] - workFnU C₀ σ ![r, q, d']
        + dist q f - workFnU C₀ σ ![r, p, f] ≤ B) :
    lamPot C₀ σ r ≤ B ∧ gamPot C₀ σ r ≤ B := by
  constructor
  · refine le_of_forall_pos_le_add ?_
    intro ε hε
    obtain ⟨t1, ⟨⟨p, q, e, e'⟩, rfl⟩, h1⟩ := sup_witness
      (⟨_, ⟨(r, r, r, r), rfl⟩⟩ : (Set.range fun t : M × M × M × M =>
        -dist r t.1 + shadow₂ C₀ σ r t.1 - dist r t.2.1 + shadow₂ C₀ σ r t.2.1
          - workFnU C₀ σ ![r, t.1, t.2.1]
          + dist t.2.2.1 t.2.2.2 - workFnU C₀ σ ![r, t.2.2.1, t.2.2.2]).Nonempty)
      (bddLam C₀ σ r) (ε / 3) (by positivity)
    obtain ⟨t2, ⟨⟨b, b'⟩, rfl⟩, h2⟩ := sup_witness
      (⟨_, ⟨(r, r), rfl⟩⟩ : (Set.range fun q : M × M =>
        dist p q.1 + dist p q.2 - workFnU C₀ σ ![r, q.1, q.2]).Nonempty)
      (bdd2 C₀ σ r p) (ε / 3) (by positivity)
    obtain ⟨t3, ⟨⟨c, c'⟩, rfl⟩, h3⟩ := sup_witness
      (⟨_, ⟨(r, r), rfl⟩⟩ : (Set.range fun w : M × M =>
        dist q w.1 + dist q w.2 - workFnU C₀ σ ![r, w.1, w.2]).Nonempty)
      (bdd2 C₀ σ r q) (ε / 3) (by positivity)
    dsimp only at h1 h2 h3
    have h2' : shadow₂ C₀ σ r p
        ≤ dist p b + dist p b' - workFnU C₀ σ ![r, b, b'] + ε / 3 := by
      rw [shadow₂]; exact h2
    have h3' : shadow₂ C₀ σ r q
        ≤ dist q c + dist q c' - workFnU C₀ σ ![r, c, c'] + ε / 3 := by
      rw [shadow₂]; exact h3
    have hb := hlam p q b b' c c' e e'
    rw [lamPot]
    linarith
  · refine le_of_forall_pos_le_add ?_
    intro ε hε
    obtain ⟨t1, ⟨⟨p, q, d, d', f⟩, rfl⟩, h1⟩ := sup_witness
      (⟨_, ⟨(r, r, r, r, r), rfl⟩⟩ : (Set.range fun t : M × M × M × M × M =>
        -dist r t.1 + shadow₂ C₀ σ r t.1 + dist r t.2.1
          + dist t.2.2.1 t.2.2.2.1
          - workFnU C₀ σ ![r, t.2.1, t.2.2.1] - workFnU C₀ σ ![r, t.2.1, t.2.2.2.1]
          + dist t.2.1 t.2.2.2.2 - workFnU C₀ σ ![r, t.1, t.2.2.2.2]).Nonempty)
      (bddGam C₀ σ r) (ε / 2) (by positivity)
    obtain ⟨t2, ⟨⟨b, b'⟩, rfl⟩, h2⟩ := sup_witness
      (⟨_, ⟨(r, r), rfl⟩⟩ : (Set.range fun w : M × M =>
        dist p w.1 + dist p w.2 - workFnU C₀ σ ![r, w.1, w.2]).Nonempty)
      (bdd2 C₀ σ r p) (ε / 2) (by positivity)
    dsimp only at h1 h2
    have h2' : shadow₂ C₀ σ r p
        ≤ dist p b + dist p b' - workFnU C₀ σ ![r, b, b'] + ε / 2 := by
      rw [shadow₂]; exact h2
    have hb := hgam p q d d' f b b'
    rw [gamPot]
    linarith
