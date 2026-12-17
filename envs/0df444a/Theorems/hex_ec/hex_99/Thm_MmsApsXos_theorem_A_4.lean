-- Prove2me | Theorems.hex_ec.hex_99.Thm_MmsApsXos_theorem_A_4
-- name    : MmsApsXos.theorem_A_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:31:34.253134+00:00
-- url     : https://prove2.me/theorems/ec992f30-7352-5899-a167-2bf14132bf9a
-- title:
--   Algorithm 2 keeps β_n ≥ 11/40 + 1/1000 for n ≥ 54
-- statement:
--   Let $\alpha=\frac{11}{40}+\frac1{1000}$ and $n\ge54$. For one XOS valuation with a normal-form APS-partition of entitlement $1/n$ and small items, after any $k\le n-1$ steps of any run of Algorithm 2 the remaining value is at least $\alpha$; in particular $\beta_n\ge\alpha$.
--
--   Differences from the source:
--   - generalization: β_n, the remaining value of a run of Algorithm 2 → the remaining value after every partial run of k ≤ n − 1 steps; reason: includes the paper's k = n − 1 and covers a run that could stop early; the proof (Lemma A.10, β_i ≥ γ^i_n for every iteration) gives all k
--   - reading: an APS partition satisfying Lemma A.2 (v(S) = v_S(S) for a linear v_S on S) → normal-form APS-partition with v additive on the subsets of each support set; reason: the proofs use exactly this ("v_j acts like an additive function on all S_j", p. 37; Lemma A.4, p. 23)
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem A.4, p. 32

import Mathlib
import Definitions.hex_36.hex_ab.Def_MmsApsXos_Algorithm2

namespace MmsApsXos

/-- **Theorem A.4** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem A.4,
p. 32). Let `α = 11/40 + 1/1000`. Then `β_n`, the remaining value after `n` steps of
Algorithm 2 for `n` agents, satisfies `β_n ≥ α` for all `n ≥ 54`.

**Formalization Note.** As for Theorem A.2: one XOS valuation, normal-form APS-partition of
`Fin m` with entitlement `1/n`, small items; the remaining value after every partial run of
`k ≤ n − 1` steps is at least `α` (the paper's `β_n` is `k = n − 1`). -/
theorem theorem_A_4 (n : ℕ) (hn : 54 ≤ n) {m : ℕ} (v : Finset (Fin m) → ℝ)
    (hv : DSICHardRev.IsXOS v) (lam : Finset (Fin m) → ℝ)
    (hlam : IsNormalAPSPartition Finset.univ v (1 / (n : ℝ)) lam)
    (hsmall : SmallItems Finset.univ v (11 / 40 + 1 / 1000)) (k : ℕ) (hk : k + 1 ≤ n)
    (Ms : ℕ → Finset (Fin m)) (hrun : IsAlg2Run v lam (11 / 40 + 1 / 1000) k Ms) :
    11 / 40 + 1 / 1000 ≤ alg2Beta v lam (Ms k) := by sorry

end MmsApsXos
