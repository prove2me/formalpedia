-- Prove2me | Theorems.hex_fd.hex_9c.Thm_OneHalfDeFinetti_lemma_IV_1
-- name    : OneHalfDeFinetti.lemma_IV_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:39.202681+00:00
-- url     : https://prove2.me/theorems/fd9cfa49-5958-5bbe-a76e-e8f2313647a2
-- title:
--   Lemma IV.1: a closest state in $\mathcal P^k$ to a symmetric Werner state can be taken Werner
-- statement:
--   Let $d\ge1$ and $\rho\in W_k$ a symmetric Werner state on $(\mathbb C^d)^{\otimes k}$. Then there is $\tau\in\mathcal P^k\cap W_k$ with $\tfrac12\|\rho-\tau\|_1\le\tfrac12\|\rho-\tau'\|_1$ for every $\tau'\in\mathcal P^k(\mathbb C^d)$: a closest state of $\mathcal P^k$ to $\rho$ is a Werner state.
--
--   Differences from the source:
--   - reading: "The closest state τ^k ∈ P^k to ρ^k is itself a Werner state" → there exists a closest state in P^k that lies in P^k ∩ W_k; reason: the proof twirls a nearest τ^k and shows T_k(τ^k) is at least as close; the stronger "every closest state is Werner" rests on the parenthetical strictness remark, which the paper does not prove and which is doubtful for the (not strictly convex) trace norm
--   - encoding: C^d, d unspecified → hypothesis 0 < d; reason: C^0 carries no states; at d = 0 (n = k = 0) the set P^k(C^0) is empty, so only this undefined case is excluded
--   - encoding: P^k(C^d) defined with probability measures → convex hull of the generating set (tensorPowMix); reason: the generating set is compact in finite dimension, so its convex hull (Carathéodory) is closed and equals the set of barycentres of probability measures; same set
-- source:
--   arXiv:quant-ph/0602130v4, Lemma IV.1, p. 10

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

/-- **Lemma IV.1** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 10). For every symmetric Werner state `ρ ∈ W_k`, some closest state to `ρ` in `P^k(ℂ^d)`
(half trace norm) is itself a Werner state, i.e. lies in `P^k ∩ W_k`. -/
theorem lemma_IV_1 (d k : ℕ) (hd : 0 < d) (ρ : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ)
    (hρ : ρ ∈ wernerSet d k) :
    ∃ τ ∈ tensorPowMix (Fin d) k ∩ wernerSet d k,
      ∀ τ' ∈ tensorPowMix (Fin d) k, tdist ρ τ ≤ tdist ρ τ' := by sorry

end OneHalfDeFinetti
