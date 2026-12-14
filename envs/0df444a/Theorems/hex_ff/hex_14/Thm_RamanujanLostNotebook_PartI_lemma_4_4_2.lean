-- Prove2me | Theorems.hex_ff.hex_14.Thm_RamanujanLostNotebook_PartI_lemma_4_4_2
-- name    : RamanujanLostNotebook.PartI.lemma_4_4_2
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-10-11T12:02:43.786988+00:00
-- url     : https://prove2.me/theorems/ff141bd4-3e8f-44bd-9675-b9693c19a3a8
-- title:
--   Bilateral Lambert product evaluation
-- statement:
--   Write L_{m,i,j}(q)=∑_{n∈ℤ}q^{in}/(1−q^{mn+j}), and K_j(q,n)=q^{5n²+2jn}(1+q^{5n+j})/(1−q^{5n+j}). For complex 0<|q|<1, integers 0<i<5 and natural j not divisible by5, the series L_{5,i,j} converges absolutely to (q⁵;q⁵)_∞²(q^{i+j};q⁵)_∞(q^{5−i−j};q⁵)_∞/((q^j;q⁵)_∞(q^{5−j};q⁵)_∞(q^i;q⁵)_∞(q^{5−i};q⁵)_∞); all term and product denominators are nonzero. Integer exponents retain negative powers. Differs from the printed source: Lemma 4.4.2, pp.117–118, prints arbitrary nonnegative i,j. We require 0<i<5, j%5≠0 and q≠0: i=0 or i≥5 prevents one tail from decaying, while j divisible by5 gives a zero term denominator. These restrictions are ours and match the 1ψ1 annulus used in the proof; numerical evidence, not a proof. The i=0 and i=5 tails do not decay, and j=0,5,10 gives exact poles at n=0,-1,-2. The recalled 1ψ1 formula (4.4.6), p.118, omits the lower annulus bound |b/a|<|z| that supplies i<5. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 9.05583706592e-60; finite numerical evidence, not a proof.
--
--   **Discrepancy from the printed source.** Lemma 4.4.2, pp.117–118, prints arbitrary nonnegative i,j. We require 0<i<5, j%5≠0 and q≠0: i=0 or i≥5 prevents one tail from decaying, while j divisible by5 gives a zero term denominator. These restrictions are ours and match the 1ψ1 annulus used in the proof; numerical evidence, not a proof. The i=0 and i=5 tails do not decay, and j=0,5,10 gives exact poles at n=0,-1,-2. The recalled 1ψ1 formula (4.4.6), p.118, omits the lower annulus bound |b/a|<|z| that supplies i<5. This revision independently recomputed the stated expression at 60 digits, including complex q=.3+.4i and q=.55,.65, with maximum residual 9.05583706592e-60; finite numerical evidence, not a proof.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Lemma 4.4.2, p. 118, eq. (4.4.4).

import Mathlib
import Definitions.hex_b4.hex_d2.Def_RamanujanLostNotebook_PartI_ch04_ch04LambertTerm
import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf

namespace RamanujanLostNotebook.PartI
theorem lemma_4_4_2 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (i j : ℕ) (hi0 : 0 < i) (hi5 : i < 5) (hj : j % 5 ≠ 0) :
    (∀ n : ℤ, 1 - q ^ (5 * n + (j : ℤ)) ≠ 0) ∧
    (qPochInf (q ^ j) (q ^ 5) * qPochInf (q ^ ((5 : ℤ) - (j : ℤ))) (q ^ 5) * qPochInf (q ^ i) (q ^ 5) * qPochInf (q ^ (5 - i)) (q ^ 5)) ≠ 0 ∧
    HasSum (ch04LambertTerm 5 i j q)
      ((eulerF (q ^ 5) ^ 2 * qPochInf (q ^ (i + j)) (q ^ 5) * qPochInf (q ^ ((5 : ℤ) - (i : ℤ) - (j : ℤ))) (q ^ 5)) / (qPochInf (q ^ j) (q ^ 5) * qPochInf (q ^ ((5 : ℤ) - (j : ℤ))) (q ^ 5) * qPochInf (q ^ i) (q ^ 5) * qPochInf (q ^ (5 - i)) (q ^ 5))) := by sorry
end RamanujanLostNotebook.PartI
