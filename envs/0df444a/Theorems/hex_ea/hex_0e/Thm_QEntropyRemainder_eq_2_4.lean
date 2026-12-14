-- Prove2me | Theorems.hex_ea.hex_0e.Thm_QEntropyRemainder_eq_2_4
-- name    : QEntropyRemainder.eq_2_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:27:08.939815+00:00
-- url     : https://prove2.me/theorems/ea0e9a3e-9b19-55f8-a110-718bd3429811
-- title:
--   Equation (2.4) — $\operatorname{Tr}[\rho^{1/2}\sigma^{1/2}]=1-\tfrac12\operatorname{Tr}[\rho^{1/2}-\sigma^{1/2}]^2$ for density matrices
-- statement:
--   For any two density matrices $\rho,\sigma$ on the same finite-dimensional space,
--   $$\operatorname{Tr}\big[\rho^{1/2}\sigma^{1/2}\big]=1-\tfrac12\operatorname{Tr}\big[(\rho^{1/2}-\sigma^{1/2})^2\big],$$
--   as complex numbers. The paper's instance is $\rho=\rho_{12}$, $\sigma=\rho_1\otimes\rho_2$.
--
--   Differences from the source:
--   - reading: density matrices on Hilbert spaces H1, H2, … (dimension not stated) → matrices over finite index types (finite-dimensional spaces); reason: the paper works with density matrices, matrix logarithms and Golden–Thompson throughout and its Example is N-dimensional; it states no trace-class or finite-entropy hypothesis that an infinite-dimensional reading would need
--   - generalization: ρ12 and ρ1⊗ρ2 → any two density matrices ρ, σ on the same space; reason: the identity uses only Tr ρ = Tr σ = 1 and ρ, σ ≥ 0; taking ρ = ρ12, σ = ρ1⊗ρ2 gives the paper's (2.4)
--   - encoding: an identity of real numbers → an identity of complex traces; reason: both traces are real for these Hermitian/positive operators; same instances
-- source:
--   E. A. Carlen, E. H. Lieb, Remainder Terms for Some Quantum Entropy Inequalities, arXiv:1402.3840v2, Equation (2.4), p. 2

import Mathlib
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_5b.hex_e2.Def_QEntropyRemainder_MatrixFunctions
import Definitions.hex_2e.hex_0b.Def_QEntropyRemainder_PartialTrace

open scoped Matrix ComplexOrder Kronecker

namespace QEntropyRemainder

open QAlgorithms (IsDensityMatrix)

/-- **Equation (2.4)** (arXiv:1402.3840v2, p. 2). For any two density matrices `ρ`, `σ` on the
same finite-dimensional space,
`Tr[ρ^{1/2} σ^{1/2}] = 1 − ½ Tr[(ρ^{1/2} − σ^{1/2})²]`
(an identity of complex numbers; both sides are in fact real). The paper's instance is
`ρ = ρ₁₂`, `σ = ρ₁ ⊗ ρ₂`. -/
theorem eq_2_4 {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ)
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    (msqrt ρ * msqrt σ).trace = 1 - (1 / 2 : ℂ) * ((msqrt ρ - msqrt σ) ^ 2).trace := by sorry

end QEntropyRemainder
