-- Prove2me | Theorems.hex_f3.hex_02.Thm_WeilConjectures_Etale_isUnramifiedAt_of_isUnramifiedAt_of_map_le
-- name    : WeilConjectures.Etale.isUnramifiedAt_of_isUnramifiedAt_of_map_le
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:53.194951+00:00
-- url     : https://prove2.me/theorems/f3022878-1533-5b00-acb4-d1fa4880b92e
-- title:
--   Unramifiedness over a subring through a factorization of maximal ideals
-- statement:
--   Let $A_1\to B'$ and $B\to B'$ be essentially of finite type, $Q$ a prime of $B'$ over primes $P$ of $A_1$ and $\mathfrak m_B$ of $B$, with $B'$ unramified over $B$ at $Q$ and $\mathfrak m_BB'_Q\subseteq PB'_Q$. If $\kappa(Q)$ is separable over $\kappa(P)$, then $B'$ is unramified over $A_1$ at $Q$.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 151.7 (tag 02FM), p. 406. Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 151.5 (tag 00UW), p. 406. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open IsLocalRing Polynomial

theorem WeilConjectures.Etale.isUnramifiedAt_of_isUnramifiedAt_of_map_le
    {A₁ B B' : Type*} [CommRing A₁] [CommRing B] [CommRing B'] [Algebra A₁ B'] [Algebra B B']
    [Algebra.EssFiniteType A₁ B'] [Algebra.EssFiniteType B B']
    (P : Ideal A₁) [P.IsPrime] (mB : Ideal B) [mB.IsPrime] (Q : Ideal B') [Q.IsPrime]
    [Q.LiesOver P] [Q.LiesOver mB] [Algebra.IsUnramifiedAt B Q]
    (hgen : mB.map (algebraMap B (Localization.AtPrime Q)) ≤
      P.map (algebraMap A₁ (Localization.AtPrime Q))) :
    letI := Localization.AtPrime.algebraOfLiesOver P Q
    Algebra.IsSeparable P.ResidueField Q.ResidueField → Algebra.IsUnramifiedAt A₁ Q := by sorry
