-- Prove2me | Theorems.hex_fa.hex_00.Thm_DistMonogamy_corollary_16
-- name    : DistMonogamy.corollary_16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:19.124062+00:00
-- url     : https://prove2.me/theorems/fa00af5e-72c8-5e72-aebe-97f9096d7c67
-- title:
--   Corollary 16 (upper bound): $\vartheta_\mu(KG_{n,k})\le\binom{n-1}{k-1}\big(1+\mu\frac{n-k}{k}\big)$ for $0\le\mu\le1$
-- statement:
--   Let $1\le k$ and $n\ge2k$ (standing assumption of Section S1). For all $0\le\mu\le1$,
--   $$\vartheta_\mu(KG_{n,k})\ \le\ \binom{n-1}{k-1}\Big(1+\mu\,\frac{n-k}{k}\Big).$$
--
--   Differences from the source:
--   - reading: standing assumption of Section S1 'n ≥ 2k' (p. 7); KG_{n,k} with binomial C(n−1, k−1) → 1 ≤ k and 2 * k ≤ n; reason: the S1 standing assumption is put in the binders; k ≥ 1 because the vertices are k-subsets and C(n−1, k−1) is used
--   - encoding: KG_{n,k}: vertices the k-subsets of [n] = {1,…,n}, edges between disjoint k-subsets → kneser n k on {S : Finset (Fin n) // S.card = k}, adjacency = distinct and disjoint; reason: 0-based labels; distinctness is automatic for k ≥ 1
--   - encoding: ϑ_µ := max of Eq. (2) → theta = sSup of the set of values of Eq. (2); reason: the set is nonempty and bounded by |V|, so the supremum is the max whenever the max exists (Lemma 13 states the attainment)
-- source:
--   Ahmed and Smith, arXiv:2607.08591v2, Corollary 16, p. 9

import Mathlib
import Definitions.hex_cd.hex_8c.Def_DistMonogamy_Theta

set_option autoImplicit false

namespace DistMonogamy

/-- Corollary 16 (Upper bound on `ϑ_µ(KG_{n,k})`), arXiv:2607.08591v2, p. 9, Eq. (S1.10).
Under the standing assumption `n ≥ 2k` of Section S1 (with `k ≥ 1`), for all `0 ≤ µ ≤ 1`,
`ϑ_µ(KG_{n,k}) ≤ C(n−1, k−1) (1 + µ (n−k)/k)`. -/
theorem corollary_16 (n k : ℕ) (hk : 1 ≤ k) (hkn : 2 * k ≤ n) (μ : ℝ) (hμ0 : 0 ≤ μ)
    (hμ1 : μ ≤ 1) :
    theta (kneser n k) μ ≤ ((n - 1).choose (k - 1) : ℝ) * (1 + μ * (((n : ℝ) - k) / k)) := by sorry

end DistMonogamy
