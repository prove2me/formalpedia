-- Prove2me | Theorems.hex_f3.hex_52.Thm_WeilConjectures_Etale_HenselNoeth_mem_pow_of_algebraMap_mem
-- name    : WeilConjectures.Etale.HenselNoeth.mem_pow_of_algebraMap_mem
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:35:39.67613+00:00
-- url     : https://prove2.me/theorems/f352bfe4-7a3c-57f5-a4ae-ba7a149dafca
-- title:
--   Contraction of powers of an extended ideal along a flat map that is an isomorphism modulo the ideal
-- statement:
--   Let $A\to S$ be a flat map of commutative rings and $I\subseteq A$ an ideal such that $A\to S/IS$ is surjective and $I$ is the contraction of $IS$. Then for every $n$, an element $a\in A$ whose image lies in $(IS)^n$ lies in $I^n$.
-- source:
--   Auxiliary lemma of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped TensorProduct
universe u
variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] (I : Ideal A)

theorem WeilConjectures.Etale.HenselNoeth.mem_pow_of_algebraMap_mem [Module.Flat A S]
    (h1 : ∀ s : S, ∃ a : A, s - algebraMap A S a ∈ I.map (algebraMap A S))
    (h2 : ∀ a : A, algebraMap A S a ∈ I.map (algebraMap A S) → a ∈ I)
    (n : ℕ) (a : A) (ha : algebraMap A S a ∈ I.map (algebraMap A S) ^ n) : a ∈ I ^ n := by sorry
