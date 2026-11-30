-- Prove2me | Theorems.hex_f0.hex_a1.Thm_FranklKupavskii2022_EMC_trace_empty_bound_of_emc
-- name    : FranklKupavskii2022.EMC.trace_empty_bound_of_emc
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:03:58.236806+00:00
-- url     : https://prove2.me/theorems/f0a14715-08e7-4475-93a4-fefbec27a59e
-- title:
--   Bound on $|\mathcal F(\emptyset)|$ from the EMC for $k-1$ (Lemma 17, all $k\ge2$)
-- statement:
--   There is $s_0$ such that for all $s\ge s_0$, $k\ge2$ and $n$ with $m:=n-s-1$ satisfying $1.666\,s(k-1)-1\le m\le\frac53 s(k-1)$ the following holds. Assume the Erdős Matching Conjecture for $(k-1)$-uniform families on $m$ points,
--   $$m(m,k-1,s)=\binom m{k-1}-\binom{m-s}{k-1}.$$
--   Then every initial family $\mathcal F\subseteq\binom{[n]}k$ with $\nu(\mathcal F)\le s$ satisfies
--   $$|\mathcal F(\emptyset)|\le0.399\,s\binom{n-s-1}{k-1},$$
--   where $\mathcal F(\emptyset)=\{F\in\mathcal F:F\cap[s+1]=\emptyset\}$.
--
--   Since $0.399<\frac{c-1}{c}$ for $c=1.666$, this yields condition (27) of Lemma 16, i.e. Lemma 17 of the paper, and it holds for every $k\ge2$, so the induction in the proof of Theorem 14 needs no separate base case $k=3$.
--
--   **Formalization Note.** $m(\cdot,\cdot,\cdot)$ is `emcMax`; $\mathcal F(\emptyset)$ is `trace s F ∅`.
-- source:
--   Frankl–Kupavskii, The Erdős Matching Conjecture and concentration inequalities, arXiv:1806.08855v3, Lemma 17 (p. 11) with proof in Appendix §10.2 (pp. 24–27); Proposition 6 (p. 4)

import Mathlib
import Definitions.hex_04.hex_dc.Def_FranklKupavskii2022_EMC_matchingNumber
import Definitions.hex_89.hex_78.Def_FranklKupavskii2022_EMC_emcMax
import Definitions.hex_4a.hex_47.Def_FranklKupavskii2022_EMC_IsInitial
import Definitions.hex_69.hex_0d.Def_FranklKupavskii2022_EMC_trace

namespace FranklKupavskii2022.EMC

theorem trace_empty_bound_of_emc :
    ∃ s₀ : ℕ, ∀ s : ℕ, s₀ ≤ s → ∀ k : ℕ, 2 ≤ k → ∀ n : ℕ,
      (1666 / 1000 : ℝ) * s * ((k : ℝ) - 1) - 1 ≤ ((n - s - 1 : ℕ) : ℝ) →
      ((n - s - 1 : ℕ) : ℝ) ≤ 5 / 3 * s * ((k : ℝ) - 1) →
      emcMax (n - s - 1) (k - 1) s =
        (n - s - 1).choose (k - 1) - (n - s - 1 - s).choose (k - 1) →
      ∀ F : Finset (Finset ℕ), F ⊆ (Finset.Icc 1 n).powersetCard k → IsInitial n k F →
      matchingNumber F ≤ s →
      ((trace s F ∅).card : ℝ) ≤ 399 / 1000 * s * ((n - s - 1).choose (k - 1) : ℝ) := by sorry

end FranklKupavskii2022.EMC
