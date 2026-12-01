-- Prove2me | solution 1 for CityMD.tree_extract
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:12:52.73367+00:00
-- url     : https://prove2.me/submissions/833fe3ff-4f44-4050-9906-fa84605f9753

import Mathlib
import Definitions.hex_b2.hex_cf.Def_CityMD

open CityMD

namespace CityMDTree

variable {S : Type}

inductive VT (S : Type) : Type
  | leaf : S → VT S
  | node : S → VT S → VT S → VT S

def VT.root : VT S → S
  | .leaf s => s
  | .node v _ _ => v

def lft {d : ℕ} (x : Fin (2 ^ (d + 1)) → S) : Fin (2 ^ d) → S :=
  fun i => x ⟨i, by have := i.2; rw [pow_succ]; omega⟩

def rgt {d : ℕ} (x : Fin (2 ^ (d + 1)) → S) : Fin (2 ^ d) → S :=
  fun i => x ⟨2 ^ d + i, by have := i.2; rw [pow_succ]; omega⟩

lemma tree_succ (g : S → S → S) (d : ℕ) (x : Fin (2 ^ (d + 1)) → S) :
    tree g (d + 1) x = g (tree g d (lft x)) (tree g d (rgt x)) := rfl

/-- Evaluate the tree with oracle queries, building the value tree. -/
def evalK {α : Type} : (d : ℕ) → (Fin (2 ^ d) → S) → (VT S → OComp (S × S) S α) →
    OComp (S × S) S α
  | 0, x, k => k (.leaf (x 0))
  | d + 1, x, k => evalK d (lft x) fun tl => evalK d (rgt x) fun tr =>
      OComp.query (tl.root, tr.root) fun v => k (.node v tl tr)

/-- The value tree, computed purely. -/
def vt (g : S → S → S) : (d : ℕ) → (Fin (2 ^ d) → S) → VT S
  | 0, x => .leaf (x 0)
  | d + 1, x => .node (g (vt g d (lft x)).root (vt g d (rgt x)).root) (vt g d (lft x)) (vt g d (rgt x))

lemma vt_root (g : S → S → S) (d : ℕ) (x : Fin (2 ^ d) → S) : (vt g d x).root = tree g d x := by
  induction d with
  | zero => rfl
  | succ d ih => rw [tree_succ, ← ih, ← ih]; rfl

lemma run_evalK {α : Type} (g : S → S → S) (d : ℕ) (x : Fin (2 ^ d) → S)
    (k : VT S → OComp (S × S) S α) :
    (evalK d x k).run (uncurried g) = (k (vt g d x)).run (uncurried g) := by
  induction d generalizing k with
  | zero => rfl
  | succ d ih =>
    simp only [evalK]; rw [ih]; rw [ih]; rfl

lemma trace_evalK {α : Type} (g : S → S → S) (d : ℕ) (x : Fin (2 ^ d) → S)
    (k : VT S → OComp (S × S) S α) :
    ((evalK d x k).trace (uncurried g)).length =
      (2 ^ d - 1) + ((k (vt g d x)).trace (uncurried g)).length := by
  induction d generalizing k with
  | zero => simp [evalK, vt]
  | succ d ih =>
    simp only [evalK]; rw [ih, ih]; simp only [OComp.trace, List.length_cons]
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
    rw [h2]; unfold uncurried; simp only [vt]; omega

variable [DecidableEq S]

def findT : VT S → VT S → Option ((S × S) × (S × S))
  | .node _ l r, .node _ l' r' =>
      if (l.root, r.root) ≠ (l'.root, r'.root) then some ((l.root, r.root), (l'.root, r'.root))
      else (findT l l').orElse fun _ => findT r r'
  | _, _ => none

lemma findT_spec (g : S → S → S) (d : ℕ) : ∀ x y : Fin (2 ^ d) → S,
    tree g d x = tree g d y →
      (∀ p q, findT (vt g d x) (vt g d y) = some (p, q) → p ≠ q ∧ uncurried g p = uncurried g q) ∧
      (x ≠ y → findT (vt g d x) (vt g d y) ≠ none) := by
  induction d with
  | zero =>
    intro x y h
    refine ⟨fun p q h' => by simp [vt, findT] at h', fun hne => absurd ?_ hne⟩
    funext i; have : i = 0 := Fin.ext (by have := i.2; simp at this; omega)
    subst this; exact h
  | succ d ih =>
    intro x y h
    rw [tree_succ, tree_succ] at h
    simp only [vt, findT, vt_root]
    by_cases hp : (tree g d (lft x), tree g d (rgt x)) = (tree g d (lft y), tree g d (rgt y))
    · rw [if_neg (not_not.mpr hp)]
      obtain ⟨hl, hr⟩ := Prod.mk.inj hp
      obtain ⟨sl, cl⟩ := ih _ _ hl
      obtain ⟨sr, cr⟩ := ih _ _ hr
      refine ⟨fun p q h' => ?_, fun hne => ?_⟩
      · cases hfl : findT (vt g d (lft x)) (vt g d (lft y)) with
        | none => rw [hfl] at h'; exact sr p q h'
        | some pq =>
          rw [hfl] at h'; simp only [Option.orElse_some, Option.some.injEq] at h'
          subst h'; exact sl p q hfl
      · by_cases hL : lft x = lft y
        · have hR : rgt x ≠ rgt y := by
            intro hR; apply hne; funext i
            by_cases hi : i.val < 2 ^ d
            · have := congrFun hL ⟨i.val, hi⟩; simpa [lft] using this
            · have hi2 : i.val < 2 ^ d * 2 := by have h0 := i.2; have h1 : 2 ^ (d + 1) = 2 ^ d * 2 := pow_succ 2 d; omega
              have := congrFun hR ⟨i.val - 2 ^ d, by omega⟩
              simp only [rgt] at this
              have e : (⟨2 ^ d + (i.val - 2 ^ d), by omega⟩ : Fin (2 ^ (d + 1))) = i := by
                ext; simp; omega
              rwa [e] at this
          cases hfl : findT (vt g d (lft x)) (vt g d (lft y)) with
          | none => rw [Option.orElse_none]; exact cr hR
          | some pq => simp
        · have := cl hL
          cases hfl : findT (vt g d (lft x)) (vt g d (lft y)) with
          | none => exact absurd hfl this
          | some pq => simp
    · rw [if_pos hp]
      refine ⟨fun p q h' => ?_, fun _ => by simp⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl⟩ := h'
      exact ⟨hp, h⟩

def E (d : ℕ) (x y : Fin (2 ^ d) → S) : OComp (S × S) S (Option ((S × S) × (S × S))) :=
  evalK d x fun t => evalK d y fun t' => OComp.pure (findT t t')

theorem tree_main :
    ∃ E : (d : ℕ) → (Fin (2 ^ d) → S) → (Fin (2 ^ d) → S) →
        OComp (S × S) S (Option ((S × S) × (S × S))),
      ∀ (g : S → S → S) (d : ℕ) (x y : Fin (2 ^ d) → S),
        (E d x y).queries (uncurried g) ≤ 2 * (2 ^ d - 1) ∧
        (x ≠ y → tree g d x = tree g d y →
          ∃ p q, (E d x y).run (uncurried g) = some (p, q) ∧ p ≠ q ∧
            uncurried g p = uncurried g q) := by
  refine ⟨E, fun g d x y => ⟨?_, fun hne heq => ?_⟩⟩
  · unfold OComp.queries E; rw [trace_evalK, trace_evalK]; simp [OComp.trace]; omega
  · unfold E; rw [run_evalK, run_evalK]; simp only [OComp.run]
    obtain ⟨s, c⟩ := findT_spec g d x y heq
    cases h : findT (vt g d x) (vt g d y) with
    | none => exact absurd h (c hne)
    | some pq => exact ⟨pq.1, pq.2, rfl, s _ _ h⟩

end CityMDTree

theorem solution {S : Type} [DecidableEq S] :
    ∃ E : (d : ℕ) → (Fin (2 ^ d) → S) → (Fin (2 ^ d) → S) →
        OComp (S × S) S (Option ((S × S) × (S × S))),
      ∀ (g : S → S → S) (d : ℕ) (x y : Fin (2 ^ d) → S),
        (E d x y).queries (uncurried g) ≤ 2 * (2 ^ d - 1) ∧
        (x ≠ y → tree g d x = tree g d y →
          ∃ p q, (E d x y).run (uncurried g) = some (p, q) ∧ p ≠ q ∧
            uncurried g p = uncurried g q) := CityMDTree.tree_main
