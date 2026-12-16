-- Prove2me | Theorems.hex_f1.hex_55.Thm_Beal_Conjecture_finite_bases
-- name    : Beal_Conjecture_finite_bases
-- status  : Proved
-- author  : @loader3229
-- created : 2026-12-10T17:32:00.152136+00:00
-- url     : https://prove2.me/theorems/f155a1c7-825f-5fb6-85a7-c3fea5d19406
-- title:
--   Beal conjecture: finitely many coprime bases (Finset.gcd form)
-- statement:
--   The weak, finitary $abc$-consequence for Beal's conjecture, in the $\mathrm{Finset.gcd}$ formulation used by the DeepMind formal-conjectures library.
--
--   Let
--   $$
--   \mathcal{B}=\{(a,b,c)\in\mathbb{N}_{>0}^3:\ \exists\,x,y,z>2,\ a^x+b^y=c^z\ \text{ and }\ \gcd\{a,b,c\}=1\}.
--   $$
--   Then $\mathcal{B}$ is finite.
--
--   Since $x,y,z>2$ is the same as $x,y,z\ge 3$ on the natural numbers, and $\gcd\{a,b,c\}=\gcd(\gcd(a,b),c)$, this is mathematically the same statement as the `beal_conjecture_finite_bases` variant. The full Beal conjecture strengthens "finite" to "empty", which is not implied by $abc$; only the finiteness of the coprime-base set follows.
--
--   **Formalization Note.** Coprimality is written as `Finset.gcd ({a,b,c} : Finset ℕ) id = 1`, matching the source formalization; exponents are existentially quantified so that the object of study is the set of bases.
-- source:
--   Beal conjecture (DeepMind formal-conjectures), https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/BealConjecture.lean

import Mathlib
open scoped BigOperators

theorem Beal_Conjecture_finite_bases :
  {t : ℕ × ℕ × ℕ | 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
     (∃ x y z : ℕ, 2 < x ∧ 2 < y ∧ 2 < z ∧ t.1 ^ x + t.2.1 ^ y = t.2.2 ^ z) ∧
     Finset.gcd ({t.1, t.2.1, t.2.2} : Finset ℕ) id = 1}.Finite := by sorry
