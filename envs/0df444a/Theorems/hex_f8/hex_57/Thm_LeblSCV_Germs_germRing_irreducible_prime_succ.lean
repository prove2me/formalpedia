-- Prove2me | Theorems.hex_f8.hex_57.Thm_LeblSCV_Germs_germRing_irreducible_prime_succ
-- name    : LeblSCV.Germs.germRing_irreducible_prime_succ
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T10:06:50.849413+00:00
-- url     : https://prove2.me/theorems/f857855a-6d8f-52cd-8591-f0410d6d37d0
-- title:
--   Induction step of Theorem 6.4.2: if ${}_{n-1}\mathcal O_0$ is a UFD, irreducibles of ${}_n\mathcal O_0$ are prime
-- statement:
--   Let $d\ge 0$ and suppose that the ring ${}_d\mathcal O_0$ of germs at $0\in\mathbb C^d$ of holomorphic functions is a unique factorization domain. Then every irreducible element $f$ of ${}_{d+1}\mathcal O_0$ is prime: whenever $f$ divides a product $gh$ in ${}_{d+1}\mathcal O_0$, it divides $g$ or $h$.
--
--   This is the induction step in the proof of Theorem 6.4.2. After a linear change of coordinates, the preparation theorem writes $f=uP$ with $u$ a unit and $P$ a Weierstrass polynomial in $z_{d+1}$ over ${}_d\mathcal O_0$; $P$ is irreducible in ${}_d\mathcal O_0[z_{d+1}]$ (Exercise 6.4.7), hence prime there because ${}_d\mathcal O_0[z_{d+1}]$ is a UFD by the Gauss lemma, and the division theorem transfers primality back to ${}_{d+1}\mathcal O_0$.
--
--   **Formalization Note.** The hypothesis is stated as in the main theorem of the mission: the `IsDomain` structure on `GermRing d 0` is part of the hypothesis and `UniqueFactorizationMonoid (GermRing d 0)` is asserted for the induced cancellative monoid.
-- source:
--   J. Lebl, Tasty Bits of Several Complex Variables, version 4.4 (2026), https://www.jirka.org/scv/scv.pdf, Chapter 6, proof of Theorem 6.4.2, p. 182 (induction on the dimension via the Gauss lemma, Theorem D.6, the preparation theorem and Exercise 6.4.7) together with the division theorem, Theorem 6.2.5, p. 175.

import Mathlib
import Definitions.hex_26.hex_45.Def_LeblSCV_Germs_holomorphicGerms

namespace LeblSCV.Germs

theorem germRing_irreducible_prime_succ (d : ℕ)
    (hA : ∃ _ : IsDomain (GermRing d 0), UniqueFactorizationMonoid (GermRing d 0))
    (f : GermRing (d + 1) 0) (hf : Irreducible f) : Prime f := by sorry

end LeblSCV.Germs
