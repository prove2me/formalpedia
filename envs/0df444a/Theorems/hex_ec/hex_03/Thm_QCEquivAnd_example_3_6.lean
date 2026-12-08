-- Prove2me | Theorems.hex_ec.hex_03.Thm_QCEquivAnd_example_3_6
-- name    : QCEquivAnd.example_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:14.737375+00:00
-- url     : https://prove2.me/theorems/ec03aeaf-a3e7-5fe1-989c-2fbdf662e45e
-- title:
--   Example 3.6 — $\mathrm{spar}(\mathrm{And}_n\circ\mathrm{Or}_2)=3^n$ and a depth-$n$ max-degree tree
-- statement:
--   For every $n$, the function $(\mathrm{And}_n\circ\mathrm{Or}_2)(x,y)=\mathrm{And}_n(\mathrm{Or}_2(x_1,y_1),\dots,\mathrm{Or}_2(x_n,y_n))$ of $2n$ variables has sparsity
--   $$\mathrm{spar}(\mathrm{And}_n\circ\mathrm{Or}_2)=3^n,$$
--   and the family $D=\{\rho_x\cup\rho_y^{\rho_x}:\rho_x\in\{0,*\}^{\{x_1,\dots,x_n\}}\}$, where $\rho_y^{\rho_x}(y_i)=0$ if $\rho_x(x_i)=*$ and $1$ if $\rho_x(x_i)=0$, is a semi-adaptive restriction tree of depth $n$ with core variables $\{x_1,\dots,x_n\}$ and a max-degree restriction tree for $\mathrm{And}_n\circ\mathrm{Or}_2$.
--
--   The example shows that non-core variables may have to be fixed differently for different core assignments.
--
--   Differences from the source:
--   - encoding: variables x_1..x_n, y_1..y_n → Fin n ⊕ Fin n (inl i = x_i, inr i = y_i); reason: a relabelling of the 2n variables
-- source:
--   S. K. Bhattacharya, F. Byramji, A. Chattopadhyay, Y. Dahiya, S. Lovett, Quantum–Classical Equivalence for And-Functions, arXiv:2606.03249v1, p. 10, Example 3.6

import Mathlib
import Definitions.hex_f0.hex_85.Def_QCEquivAnd_Gates

namespace QCEquivAnd

/-- Example 3.6 (arXiv:2606.03249v1, p. 10): `And_n ∘ Or_2` (a function of the `2n` variables
`x₁,…,x_n, y₁,…,y_n`) has sparsity `3^n`, and the family
`D = {ρ_x ∪ ρ_y^{ρ_x} : ρ_x ∈ {0,∗}^{x₁,…,x_n}}` is a semi-adaptive max-degree restriction tree
of depth `n` for it, with core variables `{x₁,…,x_n}`. -/
theorem example_3_6 (n : ℕ) :
    spar (andOrFn n) = 3 ^ n ∧
    IsSemiAdaptiveTree n (andOrTree n) ∧
    coreVars (andOrTree n) = Finset.univ.image Sum.inl ∧
    IsMaxDegTree (toPoly (boolFn (andOrFn n))) (andOrTree n) := by sorry

end QCEquivAnd
