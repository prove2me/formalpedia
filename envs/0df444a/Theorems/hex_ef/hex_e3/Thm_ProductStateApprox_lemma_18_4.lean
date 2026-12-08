-- Prove2me | Theorems.hex_ef.hex_e3.Thm_ProductStateApprox_lemma_18_4
-- name    : ProductStateApprox.lemma_18_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:15.49517+00:00
-- url     : https://prove2.me/theorems/efe3a730-f9f4-5ee5-a944-9b10e571579c
-- title:
--   Lemma 18, part 4 (QC monotonicity) — $I(X_1:X_2)\le I(Q_1:X_2)\le S(Q_1)$
-- statement:
--   For every state $\rho$ on $Q_1\otimes Q_2$ and measurements $\Lambda_1,\Lambda_2$ (finite POVMs, channels (18)),
--   $$I(X_1:X_2)_{(\Lambda_1\otimes\Lambda_2)(\rho)}\le I(Q_1:X_2)_{(\mathrm{id}\otimes\Lambda_2)(\rho)}\le S(Q_1)_\rho .$$
--   Both inequalities are part of the statement.
--
--   Differences from the source: none.
-- source:
--   F. G. S. L. Brandão, A. W. Harrow, Product-state Approximations to Quantum Ground States, arXiv:1310.0017v2, Lemma 18, part 4 (QC monotonicity), p. 19

import Mathlib
import Definitions.hex_f7.hex_e1.Def_ProductStateApprox_Quantum

open Matrix
open scoped ComplexOrder

namespace ProductStateApprox

/-- Lemma 18, part 4 (QC monotonicity), Eq. (28), p. 19: for every state `ρ` on `Q_1 ⊗ Q_2` and
measurements `Λ_i` (finite POVMs `M_i`, channels (18)),
`I(X_1 : X_2)_{(Λ_1 ⊗ Λ_2)(ρ)} ≤ I(Q_1 : X_2)_{(id ⊗ Λ_2)(ρ)} ≤ S(Q_1)_ρ` (nats). -/
theorem lemma_18_4 {α β X₁ X₂ : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (ρ : Matrix (α × β) (α × β) ℂ) (hρ : IsState ρ)
    (M₁ : X₁ → Matrix α α ℂ) (M₂ : X₂ → Matrix β β ℂ) (h₁ : IsPOVM M₁) (h₂ : IsPOVM M₂) :
    qMI (measBoth M₁ M₂ ρ) ≤ qMI (measRight M₂ ρ) ∧ qMI (measRight M₂ ρ) ≤ entropy (trR ρ) := by sorry

end ProductStateApprox
