-- Prove2me | Theorems.hex_e4.hex_d4.Thm_OneHalfDeFinetti_corollary_III_9
-- name    : OneHalfDeFinetti.corollary_III_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:51.888196+00:00
-- url     : https://prove2.me/theorems/e4d45bf2-57af-509d-9f74-4b70e5f75862
-- title:
--   Corollary III.9 (corrected: $2\le k$): $\operatorname{tr}_{n-k}\rho^{md}_{(m^d)}$ is at distance $\ge\frac d{2(n-1)}(1-\frac1{d^2})$ from $\mathcal P^k$
-- statement:
--   Let $2\le k<d$, $m\ge1$, $\lambda=(m^d)$ the diagram with $d$ rows of length $m$, and $n=md$. Then every $\tau\in\mathcal P^k(\mathbb C^d)$ satisfies
--   $$\tfrac12\|\operatorname{tr}_{n-k}\rho^n_\lambda-\tau\|_1\ge\frac{d}{2(n-1)}\Big(1-\frac1{d^2}\Big).$$
--
--   Differences from the source:
--   - correction: k < d → 2 ≤ k < d; reason: for k = 1 (and k = 0) the claim is false: P^1(C^d) contains every state, so the distance is 0 < d/(2(n−1))(1 − 1/d²); the proof traces down to two systems (tr_{k−2}τ^k ∈ P^2), which needs k ≥ 2. Excluded: k ∈ {0, 1}
--   - encoding: λ = (m^d), n = md, tr_{n−k} → hypothesis 1 ≤ m; reason: tr_{n−k} needs k ≤ n = md, and k ≥ 2 forces m ≥ 1; m = 0 is the empty diagram with n = 0
--   - encoding: the distance to P^k is lower bounded by b → every τ ∈ P^k has ½‖tr_{n−k}ρ^n_λ − τ‖₁ ≥ b; reason: an infimum is ≥ b iff every element is
--   - encoding: P^k(C^d) defined with probability measures → convex hull of the generating set (tensorPowMix); reason: the generating set is compact in finite dimension, so its convex hull (Carathéodory) is closed and equals the set of barycentres of probability measures; same set
--   - encoding: tr_{n−k} traces out n − k unspecified systems → marginal k keeps the first k sites; reason: the traced state is permutation-invariant, so the choice of sites is immaterial; one convention throughout
--   - encoding: P_λ the projector onto U^d_λ ⊗ V_λ; dim V_λ, dim U^d_λ as representation dimensions → isoProj: orthogonal projector onto span{π c_λ v} (Young symmetrizer c_λ); dimV = #standard tableaux, dimU = #semistandard tableaux; reason: Schur–Weyl duality identifies the V_λ-isotypic component with U^d_λ ⊗ V_λ; the counts are the classical dimension formulas (p. 10 of the paper uses the second); same objects
-- source:
--   arXiv:quant-ph/0602130v4, Corollary III.9, p. 10

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
import Definitions.hex_85.hex_7a.Def_OneHalfDeFinetti_Young
import Definitions.hex_af.hex_53.Def_OneHalfDeFinetti_Werner

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Corollary III.9** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 10; corrected: `2 ≤ k`). For `2 ≤ k < d`, `m ≥ 1`, the rectangular diagram
`λ = (m^d)` and `n = md`, every `τ ∈ P^k(ℂ^d)` satisfies
`‖tr_{n−k} ρ^n_λ − τ‖ ≥ d/(2(n−1)) · (1 − 1/d²)` (half trace norm). -/
theorem corollary_III_9 (d m k : ℕ) (hk : 2 ≤ k) (hkd : k < d) (hm : 1 ≤ m) :
    ∀ τ ∈ tensorPowMix (Fin d) k,
      (d : ℝ) / (2 * (((m * d : ℕ) : ℝ) - 1)) * (1 - 1 / (d : ℝ) ^ 2) ≤
        tdist (marginal k (wernerExtreme d (m * d) (rect m d))) τ := by sorry

end OneHalfDeFinetti
