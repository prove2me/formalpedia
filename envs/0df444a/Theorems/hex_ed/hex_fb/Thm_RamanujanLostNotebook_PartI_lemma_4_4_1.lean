-- Prove2me | Theorems.hex_ed.hex_fb.Thm_RamanujanLostNotebook_PartI_lemma_4_4_1
-- name    : RamanujanLostNotebook.PartI.lemma_4_4_1
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:37.386973+00:00
-- url     : https://prove2.me/theorems/edfbf677-74f9-4cdf-a959-7ff3cab68149
-- title:
--   Unilateral Lambert transformation
-- statement:
--   Write L_{m,i,j}(q)=∑_{n∈ℤ}q^{in}/(1−q^{mn+j}), and K_j(q,n)=q^{5n²+2jn}(1+q^{5n+j})/(1−q^{5n+j}). For complex |q|<1 and every positive integer j, both ∑_{n≥0}K_j(q,n) and ∑_{n≥0}q^{jn}/(1−q^{5n+j}) converge absolutely and are equal. All term denominators are nonzero. Differs from the printed source: Lemma 4.4.1, p.117, allows j=0; its n=0 denominator is then 1−q^0=0 and the right-hand terms do not tend to zero. We require j>0, an author correction. Checks at j=1,4,6 support the restricted identity; numerical evidence, not a proof. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 6.22301527786e-61; finite numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Lemma 4.4.1, p.117, allows j=0; its n=0 denominator is then 1−q^0=0 and the right-hand terms do not tend to zero. We require j>0, an author correction. Checks at j=1,4,6 support the restricted identity; numerical evidence, not a proof. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 6.22301527786e-61; finite numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Lemma 4.4.1, p. 117, eq. (4.4.3).

import Mathlib
import Definitions.hex_2c.hex_c9.Def_RamanujanLostNotebook_PartI_ch04_ch04QuadraticLambertTerm

namespace RamanujanLostNotebook.PartI
theorem lemma_4_4_1 (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) :
    (∀ n : ℕ, 1 - q ^ (5 * n + j) ≠ 0) ∧
    Summable (fun n : ℕ => ch04QuadraticLambertTerm j q (n : ℤ)) ∧
    HasSum (fun n : ℕ => q ^ (j * n) / (1 - q ^ (5 * n + j)))
      (∑' n : ℕ, ch04QuadraticLambertTerm j q (n : ℤ)) := by sorry
end RamanujanLostNotebook.PartI
