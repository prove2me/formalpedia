-- Prove2me | Theorems.hex_e2.hex_16.Thm_LefebvreVariations_emc_five_thirds_k_three
-- name    : LefebvreVariations.emc_five_thirds_k_three
-- status  : Proved
-- author  : @Secousses
-- created : 2026-11-27T08:19:11.38426+00:00
-- url     : https://prove2.me/theorems/e2166090-fbef-4a79-a897-c82f6312b204
-- title:
--   Lefebvre's variations: the Erdos matching conjecture for triple systems holds in the star range once the matching number is large enough
-- statement:
--   There is an integer $s_0$ such that for all integers $n$ and $s\ge s_0$ with $n \ge \tfrac{5}{3}s\cdot 3-\tfrac23 s$,
--   $$m(n,3,s)=\binom{n}{3}-\binom{n-s}{3},$$
--   where $m(n,k,s)$ is the largest size of a family of $k$-element subsets of $\{1,\dots,n\}$ containing no $s+1$ pairwise disjoint members.
--
--   This is the case $k=3$ (triple systems, $3$-graphs) of Theorem 1 of Frankl and Kupavskii on the Erdős Matching Conjecture, whose general statement asserts the same equality for every $k\ge1$ in the range $n\ge\tfrac53sk-\tfrac23s$ and $s\ge s_0$. The value is attained by the family of all triples meeting a fixed $s$-element set.
--
--   **Formalization Note** `emcMax n k s` is the platform definition (`Definitions.Def_FranklKupavskii2022_EMC_emcMax`): the largest cardinality of a family of `k`-subsets of `Finset.Icc 1 n` whose matching number is at most `s`. `s₀` is chosen before `n` and `s`. The threshold is compared in `ℝ`; the natural subtraction `n.choose k - (n - s).choose k` is exact because `(n-s).choose k ≤ n.choose k`.
--
--   **Why this is a variation.** This varies Theorem 1 of Frankl and Kupavskii (arXiv:1806.08855), the open platform theorem FranklKupavskii2022.EMC.erdos_matching_conjecture_five_thirds, which is stated for every k >= 1. It is the fixed-parameter case k = 3 (triple systems), so strictly more specific than the parent, which quantifies over all k and is not formally linked to this instance. Truth: it is the k = 3 instance of Theorem 1, which I read in the arXiv version, and the paper recalls that the conjecture is settled for k = 3 (Luczak-Mieczkowska, Frankl). The authors use the k = 3 case as the base of an induction on k in their Theorem 14. Not a duplicate: the only published variation of this family is the s = 1 case.
--
--   **Attribution.** This statement belongs to *Lefebvre's variations*, a series proposed by Erwan Lefebvre: each variation plays an open problem of the platform at its first non-trivial size, so that it can be settled and then reused to attack the open problem itself.
-- source:
--   Frankl, P. and Kupavskii, A., The Erdos Matching Conjecture and concentration inequalities, J. Combin. Theory Ser. B 157 (2022) 366-400 (journal reference cited from memory); arXiv:1806.08855v3, Theorem 1 (p. 2), which I read: m(n,k,s) = C(n,k) - C(n-s,k) for n >= (5/3)sk - (2/3)s and s >= s_0. On p. 2 the same paper recalls that the Erdos Matching Conjecture is proved for k = 2 by Erdos and Gallai (1959) and for k = 3 by Luczak and Mieczkowska (all n, s >= s_0) and completely by Frankl (Discrete Appl. Math. 2017) (those three references not read, cited via the paper).

import Mathlib
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax

set_option autoImplicit false

namespace LefebvreVariations

open FranklKupavskii2022.EMC

theorem emc_five_thirds_k_three :
    ∃ s₀ : ℕ, ∀ n s : ℕ, s₀ ≤ s →
      (5 / 3 : ℝ) * s * 3 - (2 / 3) * s ≤ n →
      emcMax n 3 s = n.choose 3 - (n - s).choose 3 := by
  sorry

end LefebvreVariations
