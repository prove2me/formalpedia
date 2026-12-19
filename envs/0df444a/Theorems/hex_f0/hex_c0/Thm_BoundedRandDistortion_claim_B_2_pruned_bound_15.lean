-- Prove2me | Theorems.hex_f0.hex_c0.Thm_BoundedRandDistortion_claim_B_2_pruned_bound_15
-- name    : BoundedRandDistortion.claim_B_2_pruned_bound_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:13:35.725632+00:00
-- url     : https://prove2.me/theorems/f0c00ab1-b115-5991-a1fe-694d24b8c250
-- title:
--   Claim B.2 — the pruned-rule bound is at most $15$
-- statement:
--   Let $\tilde\beta=\frac19L_k$ and $\varepsilon_2=\frac1k$. For every integer $k\ge7$: $(1+2\lambda(\frac12+\tilde\beta,k,\varepsilon_2))(\frac4{1/2+\tilde\beta}-3)\le15$.
--
--   Differences from the source: none.
-- source:
--   arXiv:2602.08871v2, Claim B.2, p. 45 (PDF 47)

import Definitions.hex_89.hex_aa.Def_BoundedRandDistortion_lam

set_option autoImplicit false

open scoped Classical BigOperators

namespace BoundedRandDistortion

/-- Claim B.2 (PDF p. 47). With `β̃ = L_k/9` and `ε₂ = 1/k`, for every integer `k ≥ 7`:
`(1 + 2λ(1/2 + β̃, k, ε₂)) (4/(1/2 + β̃) − 3) ≤ 15`. -/
theorem claim_B_2_pruned_bound_15 (k : ℕ) (hk : 7 ≤ k) :
    (1 + 2 * lam (1 / 2 + 1 / 9 * Lk k) k (1 / (k : ℝ))) *
      (4 / (1 / 2 + 1 / 9 * Lk k) - 3) ≤ 15 := by sorry

end BoundedRandDistortion
