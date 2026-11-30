-- Prove2me | Theorems.hex_f7.hex_b2.Thm_RecoveryStorage3SUM_Tradeoff_light_sq_sum_eq_iff
-- name    : RecoveryStorage3SUM.Tradeoff.light_sq_sum_eq_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:05:06.208374+00:00
-- url     : https://prove2.me/theorems/f7b2652f-973d-59c4-91a8-46bbe926615c
-- title:
--   Lemma 4.3 case 2, equality: $\sum\mathrm{count}^2=M\sum\mathrm{count}$ iff all counts $\in\{0,M\}$
-- statement:
--   When the light-value bound in case 2 of Lemma 4.3 (p.11) is attained.
--
--   Let $A,B,U$ be finite sets of integers. For $s\in U$ let $\mathrm{count}(s)=|\{a\in A:\ s-a\in B\}|$ be the number of representations $s=a+b$ with $a\in A$, $b\in B$. Suppose every $s\in U$ is light: $\mathrm{count}(s)\le M$. Then $\sum_{s\in U}\mathrm{count}(s)^2\le M\sum_{s\in U}\mathrm{count}(s)$, and
--
--   $$\sum_{s\in U}\mathrm{count}(s)^2=M\sum_{s\in U}\mathrm{count}(s)\iff \mathrm{count}(s)\in\{0,M\}\ \text{ for every } s\in U .$$
--
--   In case 2 of Lemma 4.3, the pairs $a\ne a'$ with a common unmarked sum contribute at most $(2/L)\sum_{s\text{ unmarked}}\mathrm{count}(s)^2$. The paper bounds this using $\mathrm{count}(s)\le n^\delta\log^2n$ for unmarked $s$. The statement characterizes when that step is lossless: precisely when every represented unmarked value has exactly the threshold number of representations.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 4.1, proof of Lemma 4.3, case 2 ('(2/L) * sum_{s unmarked} count(s)^2 <= (2/L) * n^delta log^2 n * sum_{s unmarked} count(s)'), p.11; equality case

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Equality case of the bound used in case 2 of the proof of Lemma 4.3, p.11: if every value
`s ∈ U` is light, `count(s) = |{a ∈ A : s - a ∈ B}| ≤ M`, then `∑_{s ∈ U} count(s)² ≤ M ∑_s count(s)`
holds with equality if and only if every `count(s)` is `0` or exactly `M`. So the bound is tight
exactly when all represented light values sit at the threshold. -/
theorem light_sq_sum_eq_iff (A B U : Finset ℤ) (M : ℕ)
    (hM : ∀ s ∈ U, (A.filter (fun a => s - a ∈ B)).card ≤ M) :
    ∑ s ∈ U, (A.filter (fun a => s - a ∈ B)).card ^ 2 =
        M * ∑ s ∈ U, (A.filter (fun a => s - a ∈ B)).card ↔
      ∀ s ∈ U, (A.filter (fun a => s - a ∈ B)).card = 0 ∨
        (A.filter (fun a => s - a ∈ B)).card = M := by sorry

end RecoveryStorage3SUM.Tradeoff
