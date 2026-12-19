-- Prove2me | Theorems.hex_eb.hex_c7.Thm_MixedPB_large_tie_mes_outcome_exists
-- name    : MixedPB.large_tie_mes_outcome_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:22:27.659684+00:00
-- url     : https://prove2.me/theorems/ebc7a54d-44d0-5f0e-bac4-f9790d3cfdb0
-- title:
--   MES with large-project tie-breaking: existence and refinement
-- statement:
--   **MES with tie-breaking in favor of large projects is well defined and is a special case of MES.**
--
--   Let $I$ be a participatory budgeting instance with positive satisfaction values $\mu(p)>0$. Let $P_0$ be a set of pre-selected projects and $(b_i)_{i\in N}$ nonnegative initial voter budgets. Consider MES in which, whenever several purchasable projects attain the minimum price $\rho$, a most expensive one among them is selected. Then:
--
--   1. such a run always terminates, so an outcome of MES with large-project tie-breaking exists;
--   2. every such outcome is an ordinary MES outcome, that is, an outcome of MES under some tie-breaking.
--
--   Theorem 4 and Propositions 7–8 state their counterexamples for "MES ... the second rule in $\mathcal R$ and the first rule in $\mathcal R$ is Greedy (both tie-breaking in favor of large projects)". This result guarantees that the large-project tie-breaking is always realizable. Since it is one admissible tie-breaking of MES, statements about all MES outcomes apply to it.
--
--   **Formalization Note** Large-tie runs are `LargeTieMESRun`, whose steps use `MESSelectsLarge`: a minimum-rate purchasable project of maximum cost among all purchasable projects with the same least rate.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Theorem 4 (PDF p. 12: 'both tie-breaking in favor of large projects') and MES definition (Section 2, PDF p. 4: ties broken arbitrarily)

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

theorem large_tie_mes_outcome_exists {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ q, 0 < μ q) (P₀ : Finset P)
    (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) :
    (∃ Pstar, IsLargeTieMESOutcome I μ P₀ b Pstar) ∧
    ∀ Pstar, IsLargeTieMESOutcome I μ P₀ b Pstar → IsMESOutcome I μ P₀ b Pstar := by sorry

end MixedPB
