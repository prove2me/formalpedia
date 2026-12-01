-- Prove2me | solution 1 for CityMD.cr
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:12:51.477992+00:00
-- url     : https://prove2.me/submissions/a117a6fd-7afd-46e7-ab4d-7ef6991c78a8

import Mathlib
import Definitions.hex_b2.hex_cf.Def_CityMD
import Theorems.hex_ee.hex_d6.Thm_CityMD_extract

open Cryptography.MerkleDamgard CityMD

namespace CityMDCr

def mapOut {Q R α β : Type} (g : α → β) : OComp Q R α → OComp Q R β
  | OComp.pure a => OComp.pure (g a)
  | OComp.query q k => OComp.query q fun r => mapOut g (k r)

lemma run_mapOut {Q R α β : Type} (g : α → β) (O : Q → R) (A : OComp Q R α) :
    (mapOut g A).run O = g (A.run O) := by
  induction A with
  | pure a => rfl
  | query q k ih => exact ih _

lemma trace_mapOut {Q R α β : Type} (g : α → β) (O : Q → R) (A : OComp Q R α) :
    (mapOut g A).trace O = A.trace O := by
  induction A with
  | pure a => rfl
  | query q k ih => simp only [mapOut, OComp.trace]; rw [ih]

lemma prob_mono {Ω : Type} [Fintype Ω] (E F : Ω → Prop) (h : ∀ ω, E ω → F ω) :
    prob E ≤ prob F := by
  classical
  unfold prob
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun ω hω => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    convert h ω (by convert hω))

theorem cr_main {K S B M : Type} [Fintype K] [DecidableEq S] [DecidableEq B]
    [Inhabited S] [Inhabited B] (pad : M → List B) (hpad : SuffixFree pad) (iv : S) :
    ∃ E : List B → List B → OComp (S × B) S ((S × B) × (S × B)),
      ∀ (f : K → S → B → S) (A : K → M × M),
        (∀ k, (E (pad (A k).1) (pad (A k).2)).queries (uncurried (f k)) ≤
          (pad (A k).1).length + (pad (A k).2).length) ∧
        advCR (fun k => mdHash (f k) iv pad) A ≤
          advCR (fun k => uncurried (f k))
            (fun k => (E (pad (A k).1) (pad (A k).2)).run (uncurried (f k))) := by
  obtain ⟨E, hE⟩ := (CityMD.extract : ∃ E : S → List B → List B → _, _)
  refine ⟨fun bs bs' => mapOut (fun o => o.getD default) (E iv bs bs'), fun f A => ⟨?_, ?_⟩⟩
  · intro k
    unfold OComp.queries; rw [trace_mapOut]
    exact (hE (f k) iv _ _).1
  · unfold advCR
    apply prob_mono
    rintro k ⟨hne, heq⟩
    obtain ⟨p, q, hrun, hpq, hcol⟩ := (hE (f k) iv (pad (A k).1) (pad (A k).2)).2 heq
      (hpad _ _ hne) (hpad _ _ (Ne.symm hne))
    simp only []
    rw [run_mapOut, hrun]
    exact ⟨hpq, hcol⟩

end CityMDCr

theorem solution {K S B M : Type} [Fintype K] [DecidableEq S] [DecidableEq B]
    [Inhabited S] [Inhabited B] (pad : M → List B) (hpad : SuffixFree pad) (iv : S) :
    ∃ E : List B → List B → OComp (S × B) S ((S × B) × (S × B)),
      ∀ (f : K → S → B → S) (A : K → M × M),
        (∀ k, (E (pad (A k).1) (pad (A k).2)).queries (uncurried (f k)) ≤
          (pad (A k).1).length + (pad (A k).2).length) ∧
        advCR (fun k => mdHash (f k) iv pad) A ≤
          advCR (fun k => uncurried (f k))
            (fun k => (E (pad (A k).1) (pad (A k).2)).run (uncurried (f k))) :=
  CityMDCr.cr_main pad hpad iv

