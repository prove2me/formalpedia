-- Prove2me | Theorems.hex_de.hex_e3.Thm_RecoveryStorage3SUM_Tradeoff_coeff_bound
-- name    : RecoveryStorage3SUM.Tradeoff.coeff_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:55:06.515295+00:00
-- url     : https://prove2.me/theorems/dee3a0ec-dd19-5dff-b9c9-f10aa9bd4f3f
-- title:
--   Section 5.3: $|U_1(r)|\le|A||B|\,2M$, $|U_2(r)|\le|A||B|(2M)^2$
-- statement:
--   Polynomial magnitude of the check coefficients, Section 5.3 (Computing the check), p.15.
--
--   Let $A,B\subseteq\mathbb Z$ be finite with $|a|\le M$ for all $a\in A$ and $|b|\le M$ for all $b\in B$, and let $S\subseteq A\times B$ (for instance, the class of a residue $r$). Then
--
--   $$\Bigl|\sum_{(a,b)\in S}(a+b)\Bigr|\le|A|\,|B|\cdot2M\qquad\text{and}\qquad\Bigl|\sum_{(a,b)\in S}(a+b)^2\Bigr|\le|A|\,|B|\cdot(2M)^2.$$
--
--   With $S$ the class of $r$, these sums are $U_1(r)$ and $U_2(r)$. Since the input integers are bounded by $n^{O(1)}$, all coefficients of the polynomial products computed by the FFT are integers of absolute value $n^{O(1)}$. This justifies the paper's remark that arithmetic on them costs $\tilde O(1)$ per operation.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, Computing the check ('All coefficients are integers of absolute value n^{O(1)}'), p.15

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.3, p.15 ("All coefficients are integers of absolute value `n^{O(1)}`"): if
`|a|, |b| ≤ M` on `A`, `B`, then for any set `S ⊆ A × B` of pairs (e.g. the class of `r`),
`|∑_S (a + b)| ≤ |A| |B| · 2M` and `|∑_S (a + b)²| ≤ |A| |B| · (2M)²`; so `U₁(r)`, `U₂(r)` are
polynomially bounded when `M = n^{O(1)}`. -/
theorem coeff_bound (A B : Finset ℤ) (M : ℤ) (hA : ∀ a ∈ A, |a| ≤ M) (hB : ∀ b ∈ B, |b| ≤ M)
    (S : Finset (ℤ × ℤ)) (hS : S ⊆ A ×ˢ B) :
    |∑ x ∈ S, (x.1 + x.2)| ≤ (A.card * B.card : ℕ) * (2 * M) ∧
    |∑ x ∈ S, (x.1 + x.2) ^ 2| ≤ (A.card * B.card : ℕ) * (2 * M) ^ 2 := by sorry

end RecoveryStorage3SUM.Tradeoff
