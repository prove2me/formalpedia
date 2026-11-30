-- Prove2me | Theorems.hex_dd.hex_d4.Thm_RecoveryStorage3SUM_Tradeoff_clean_out_complete
-- name    : RecoveryStorage3SUM.Tradeoff.clean_out_complete
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:07:22.436215+00:00
-- url     : https://prove2.me/theorems/ddd49f81-bfbe-5e2a-a66d-5cc4ad51398e
-- title:
--   Claim 5.2: in a clean run, $\mathrm{out}=M_r$ contains every pair with $a+b\ne c$
-- statement:
--   A clean run that recovers $M_r$ misses only pairs summing to the target, from the proof of Claim 5.2, Section 5.3, p.16.
--
--   Let $\mathrm{cls}\subseteq\mathbb Z\times\mathbb Z$ be a finite set of pairs (the class of the residue $r$), let $C^\star\subseteq\mathbb Z$ be the marked set, and let $c$ be a target. Suppose the run is *clean* for $c$: every pair $(a,b)\in\mathrm{cls}$ with $a+b\in C^\star$ satisfies $a+b=c$. Let
--
--   $$\mathrm{out}=M_r=\{(a,b)\in\mathrm{cls}:\ a+b\notin C^\star\}.$$
--
--   Then
--
--   1. $\{(a,b)\in\mathrm{cls}:\ a+b\ne c\}\subseteq\mathrm{out}$;
--   2. every pair $(a,b)\in\mathrm{cls}$ that is not in $\mathrm{out}$ satisfies $a+b=c$.
--
--   In words: in a clean run, a pair of the class whose sum differs from $c$ is unmarked, so it lies in $M_r$. Combined with the equality case of Claim 5.1, this shows that such a run is certified for $c$, which is the second statement of Claim 5.2.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, proof of Claim 5.2 ('consider a pair in the class of r whose sum differs from c. Its sum is unmarked, because in a clean run the class of r contains no marked value other than c. Hence the pair belongs to M_r = out'), p.16

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Proof of Claim 5.2, second statement, p.16: in a run that is clean for `c` (the class of
`r` contains no marked value other than `c`), every pair of the class whose sum differs from
`c` is unmarked, hence belongs to `M_r`. So if `out = M_r`, every pair of the class missing from
`out` sums to `c`. -/
theorem clean_out_complete (cls : Finset (ℤ × ℤ)) (marked : Finset ℤ) (c : ℤ)
    (hclean : ∀ x ∈ cls, x.1 + x.2 ∈ marked → x.1 + x.2 = c) (out : Finset (ℤ × ℤ))
    (hout : out = cls.filter (fun x => x.1 + x.2 ∉ marked)) :
    cls.filter (fun x => x.1 + x.2 ≠ c) ⊆ out ∧ ∀ x ∈ cls, x ∉ out → x.1 + x.2 = c := by sorry

end RecoveryStorage3SUM.Tradeoff
