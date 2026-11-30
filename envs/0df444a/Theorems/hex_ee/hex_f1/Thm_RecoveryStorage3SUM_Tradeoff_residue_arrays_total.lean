-- Prove2me | Theorems.hex_ee.hex_f1.Thm_RecoveryStorage3SUM_Tradeoff_residue_arrays_total
-- name    : RecoveryStorage3SUM.Tradeoff.residue_arrays_total
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:16:07.519931+00:00
-- url     : https://prove2.me/theorems/eef1ba26-e72a-5f9e-a7f1-97ea78f2e3a1
-- title:
--   Section 5.3: $\sum_{u\in[p]}S_e[u]=\sum_{a\in A}a^e$
-- statement:
--   The residue arrays of the certification check partition the power sums of $A$, from Section 5.3 ('Computing the check'), p.15.
--
--   Let $A\subseteq\mathbb Z$ be finite, let $p$ be a positive integer, and let $e\in\mathbb N$. For $u\in[p]=\{0,1,\dots,p-1\}$ define
--
--   $$S_e[u]=\sum_{a\in A:\ a\equiv u \pmod p}a^e .$$
--
--   Then
--
--   $$\sum_{u\in[p]}S_e[u]=\sum_{a\in A}a^e,\qquad \sum_{u\in[p]}\bigl|\{a\in A:\ a\equiv u\pmod p\}\bigr|=|A| .$$
--
--   So the arrays $S_0,S_1,S_2$, which hold the number of elements of $A$ of each residue, their sum, and the sum of their squares, together account for every element of $A$ exactly once. This is why a single scan of $A$ fills them in $O(n+p)$ time. The same holds for the arrays $T_e$ of $B$.
--
--   **Formalization Note** The residue $a\bmod p$ is Lean's `a % p`, which lies in $[0,p)$ for $p>0$.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 5.3, 'Computing the check' (definition of S_e[u], T_e[u]; 'One scan of A and one scan of B compute these six arrays in O(n+p) time'), p.15

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 5.3, p.15: the residue arrays `S_e[u] = ∑_{a ∈ A, a ≡ u (mod p)} a^e` for
`u ∈ [p]` partition the power sum of `A`: `∑_u S_e[u] = ∑_{a ∈ A} a^e`, and the counts
`S_0[u]` add up to `|A|`. -/
theorem residue_arrays_total (A : Finset ℤ) (p : ℤ) (hp : 0 < p) (e : ℕ) :
    ∑ u ∈ Finset.Ico 0 p, (∑ a ∈ A.filter (fun a => a % p = u), a ^ e) = ∑ a ∈ A, a ^ e ∧
    ∑ u ∈ Finset.Ico 0 p, ((A.filter (fun a => a % p = u)).card : ℤ) = A.card := by sorry

end RecoveryStorage3SUM.Tradeoff
