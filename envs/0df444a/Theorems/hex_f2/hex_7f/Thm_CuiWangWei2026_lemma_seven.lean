-- Prove2me | Theorems.hex_f2.hex_7f.Thm_CuiWangWei2026_lemma_seven
-- name    : CuiWangWei2026.lemma_seven
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:13:59.126773+00:00
-- url     : https://prove2.me/theorems/f27f821f-0dca-564d-aa01-9459908b16ab
-- title:
--   Lemma 2.1: the seven-goods lemma
-- statement:
--   Let O be seven goods. Three core agents hold disjoint pairs in O, every other agent holds a distinct singleton outside O, these singletons use all goods outside O, and every agent values her bundle at least as much as each single good of O. Then some allocation admissible for O gives each outside agent at least the value of her original singleton and is either complete, or has three pairs inside O, exactly one spare, and an unenvied singleton outside O.
-- source:
--   G. Cui, Z. Wang and Z. Wei, The Exact Threshold for EFX with Monotone Valuations, arXiv:2612.20620 (2026), Lemma 2.1

import Definitions.hex_c6.hex_bc.Def_CuiWangWei2026_Defs
import Mathlib

namespace CuiWangWei2026

open Finset

theorem lemma_seven (n m : ℕ) (v : Valuations n m) (hv : IsMonotoneVal v) (hnn : IsNonnegVal v)
    (O : Finset (Fin m)) (hO : O.card = 7) (X₀ : Fin n → Finset (Fin m))
    (core : Finset (Fin n)) (hcore : core.card = 3) (hX₀ : IsAllocation X₀)
    (hpair : ∀ i ∈ core, X₀ i ⊆ O ∧ (X₀ i).card = 2)
    (hsing : ∀ i ∉ core, ∃ g ∉ O, X₀ i = {g})
    (hcover : ∀ g ∉ O, ∃ i, g ∈ X₀ i)
    (hguar : ∀ i, ∀ g ∈ O, v i {g} ≤ v i (X₀ i)) :
    ∃ X : Fin n → Finset (Fin m), IsAdmissible v O X ∧ (∀ i ∉ core, v i (X₀ i) ≤ v i (X i)) ∧
      (IsCompleteAlloc X ∨
        ((∃ c : Finset (Fin n), c.card = 3 ∧ ∀ i ∈ c, X i ⊆ O ∧ (X i).card = 2) ∧
          (spares X).card = 1 ∧
          ∃ k : Fin n, ∃ h : Fin m, h ∉ O ∧ X k = {h} ∧ ∀ j, v j {h} ≤ v j (X j))) := by
  sorry

end CuiWangWei2026
