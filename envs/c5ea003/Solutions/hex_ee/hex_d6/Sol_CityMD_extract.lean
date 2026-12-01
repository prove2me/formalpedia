-- Prove2me | solution 1 for CityMD.extract
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:12:50.959324+00:00
-- url     : https://prove2.me/submissions/f826e01c-0d99-4a56-8738-db01680f2db3

import Mathlib
import Definitions.hex_b2.hex_cf.Def_CityMD

open Cryptography.MerkleDamgard CityMD

namespace CityMDSol

variable {S B : Type}

/-- Query the chain `s, b₁, b₂, …`, collecting the query pairs, then continue. -/
def chainK {α : Type} : S → List B → (List (S × B) → OComp (S × B) S α) → OComp (S × B) S α
  | _, [], k => k []
  | s, b :: bs, k => OComp.query (s, b) fun s' => chainK s' bs fun l => k ((s, b) :: l)

/-- The query pairs of the chain, computed with oracle `O`. -/
def pairs (O : S × B → S) : S → List B → List (S × B)
  | _, [] => []
  | s, b :: bs => (s, b) :: pairs O (O (s, b)) bs

/-- Scan two pair lists from the front for the first distinct pair. -/
def findP [DecidableEq S] [DecidableEq B] : List (S × B) → List (S × B) → Option ((S × B) × (S × B))
  | p :: r, p' :: r' => if p ≠ p' then some (p, p') else findP r r'
  | _, _ => none

/-- The extractor. -/
def E [DecidableEq S] [DecidableEq B] (iv : S) (bs bs' : List B) :
    OComp (S × B) S (Option ((S × B) × (S × B))) :=
  chainK iv bs fun l => chainK iv bs' fun l' => OComp.pure (findP l.reverse l'.reverse)

lemma run_chainK {α : Type} (O : S × B → S) (s : S) (bs : List B)
    (k : List (S × B) → OComp (S × B) S α) :
    (chainK s bs k).run O = (k (pairs O s bs)).run O := by
  induction bs generalizing s k with
  | nil => rfl
  | cons b bs ih => simp only [chainK, OComp.run, pairs]; exact ih _ _

lemma trace_chainK {α : Type} (O : S × B → S) (s : S) (bs : List B)
    (k : List (S × B) → OComp (S × B) S α) :
    ((chainK s bs k).trace O).length = bs.length + ((k (pairs O s bs)).trace O).length := by
  induction bs generalizing s k with
  | nil => simp [chainK, pairs]
  | cons b bs ih =>
    simp only [chainK, OComp.trace, List.length_cons, pairs]; rw [ih]; omega

lemma hash_append (f : S → B → S) (iv : S) (bs : List B) (b : B) :
    hash f iv (bs ++ [b]) = f (hash f iv bs) b := by
  induction bs generalizing iv with
  | nil => rfl
  | cons c bs ih => exact ih _

lemma pairs_append (f : S → B → S) (iv : S) (bs : List B) (b : B) :
    pairs (uncurried f) iv (bs ++ [b]) = pairs (uncurried f) iv bs ++ [(hash f iv bs, b)] := by
  induction bs generalizing iv with
  | nil => rfl
  | cons c bs ih => simp only [List.cons_append, pairs]; rw [ih]; rfl

/-- Pairs in reverse order, indexed by the reversed block list. -/
def revPairs (f : S → B → S) (iv : S) : List B → List (S × B)
  | [] => []
  | b :: r => (hash f iv r.reverse, b) :: revPairs f iv r

lemma pairs_reverse (f : S → B → S) (iv : S) (r : List B) :
    (pairs (uncurried f) iv r.reverse).reverse = revPairs f iv r := by
  induction r with
  | nil => rfl
  | cons b r ih => rw [List.reverse_cons, pairs_append, List.reverse_append, ih]; rfl

lemma findP_spec [DecidableEq S] [DecidableEq B] (f : S → B → S) (iv : S) :
    ∀ r r' : List B, hash f iv r.reverse = hash f iv r'.reverse → ¬ r <+: r' → ¬ r' <+: r →
      ∃ p q, findP (revPairs f iv r) (revPairs f iv r') = some (p, q) ∧ p ≠ q ∧
        uncurried f p = uncurried f q := by
  intro r
  induction r with
  | nil => intro r' _ h; exact absurd (List.nil_prefix) h
  | cons b r ih =>
    intro r' heq h1 h2
    cases r' with
    | nil => exact absurd (List.nil_prefix) h2
    | cons b' r' =>
      rw [List.reverse_cons, List.reverse_cons, hash_append, hash_append] at heq
      simp only [revPairs, findP]
      by_cases hp : (hash f iv r.reverse, b) = (hash f iv r'.reverse, b')
      · rw [if_neg (not_not.mpr hp)]
        obtain ⟨h1', rfl⟩ := Prod.mk.inj hp
        refine ih r' h1' ?_ ?_
        · intro h; exact h1 ((List.prefix_cons_inj b).mpr h)
        · intro h; exact h2 ((List.prefix_cons_inj b).mpr h)
      · rw [if_pos hp]; exact ⟨_, _, rfl, hp, heq⟩

theorem extract_main {S B : Type} [DecidableEq S] [DecidableEq B] :
    ∃ E : S → List B → List B → OComp (S × B) S (Option ((S × B) × (S × B))),
      ∀ (f : S → B → S) (iv : S) (bs bs' : List B),
        (E iv bs bs').queries (uncurried f) ≤ bs.length + bs'.length ∧
        (hash f iv bs = hash f iv bs' → ¬ bs <:+ bs' → ¬ bs' <:+ bs →
          ∃ p q, (E iv bs bs').run (uncurried f) = some (p, q) ∧ p ≠ q ∧
            uncurried f p = uncurried f q) := by
  refine ⟨E, fun f iv bs bs' => ⟨?_, ?_⟩⟩
  · unfold OComp.queries E
    rw [trace_chainK, trace_chainK]; simp [OComp.trace]
  · intro heq h1 h2
    unfold E
    rw [run_chainK, run_chainK]
    simp only [OComp.run]
    have e1 := pairs_reverse f iv bs.reverse
    have e2 := pairs_reverse f iv bs'.reverse
    rw [List.reverse_reverse] at e1 e2
    rw [e1, e2]
    refine findP_spec f iv bs.reverse bs'.reverse (by simpa using heq) ?_ ?_
    · rwa [List.reverse_prefix]
    · rwa [List.reverse_prefix]

end CityMDSol

theorem solution {S B : Type} [DecidableEq S] [DecidableEq B] :
    ∃ E : S → List B → List B → OComp (S × B) S (Option ((S × B) × (S × B))),
      ∀ (f : S → B → S) (iv : S) (bs bs' : List B),
        (E iv bs bs').queries (uncurried f) ≤ bs.length + bs'.length ∧
        (hash f iv bs = hash f iv bs' → ¬ bs <:+ bs' → ¬ bs' <:+ bs →
          ∃ p q, (E iv bs bs').run (uncurried f) = some (p, q) ∧ p ≠ q ∧
            uncurried f p = uncurried f q) := CityMDSol.extract_main
