-- Prove2me | Theorems.hex_e4.hex_d8.Thm_OneHalfDeFinetti_corollary_II_3
-- name    : OneHalfDeFinetti.corollary_II_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:40.631922+00:00
-- url     : https://prove2.me/theorems/e4d8d533-e629-57c4-a5b8-cd80fae35895
-- title:
--   Corollary II.3: marginals of symmetric pure states are $2dk/n$-close to $\mathcal P^{(k)}(\mathbb C^d)$
-- statement:
--   Let $d\ge1$, $k\le n$ and $|\Psi\rangle\in\operatorname{Sym}^n(\mathbb C^d)$ a unit vector. Then $\xi^k=\operatorname{tr}_{n-k}|\Psi\rangle\langle\Psi|$ is $\varepsilon$-close to $\mathcal P^{(k)}(\mathbb C^d)=\operatorname{conv}\{|\varphi\rangle\langle\varphi|^{\otimes k}\}$ for $\varepsilon=2dk/n$: some $\tau\in\mathcal P^{(k)}(\mathbb C^d)$ has $\tfrac12\|\xi^k-\tau\|_1\le 2dk/n$.
--
--   Differences from the source:
--   - encoding: P^(k)(C^d) defined with probability measures → convex hull of the generating set (hartreeT); reason: the generating set is compact in finite dimension, so its convex hull (Carathéodory) is closed and equals the set of barycentres of probability measures; same set
--   - encoding: tr_{n−k} traces out n − k unspecified systems → marginal k keeps the first k sites; reason: the traced state is permutation-invariant, so the choice of sites is immaterial; one convention throughout
--   - encoding: C^d, d unspecified → hypothesis 0 < d; reason: C^0 carries no states; at d = 0 (n = k = 0) the set P^k(C^0) is empty, so only this undefined case is excluded
-- source:
--   arXiv:quant-ph/0602130v4, Corollary II.3, p. 3

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
import Definitions.hex_f9.hex_db.Def_ArgmaxDeFinetti_vnorm

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Corollary II.3** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 3). For a unit vector `|Ψ⟩ ∈ Sym^n(ℂ^d)` and `k ≤ n`, `tr_{n−k} |Ψ⟩⟨Ψ|` is within
`2dk/n` (half trace norm) of `P^{(k)}(ℂ^d)`, the convex combinations of pure products `|φ⟩⟨φ|^{⊗k}`. -/
theorem corollary_II_3 (d n k : ℕ) (hd : 0 < d) (hkn : k ≤ n) (Ψ : (Fin n → Fin d) → ℂ)
    (hΨ : ArgmaxDeFinetti.vnorm Ψ = 1) (hsym : IsSymVec Ψ) :
    ∃ τ ∈ hartreeT (Fin d) k, tdist (marginal k (ketbra Ψ)) τ ≤ 2 * (d : ℝ) * (k : ℝ) / (n : ℝ) := by sorry

end OneHalfDeFinetti
