-- Prove2me | Theorems.hex_ff.hex_be.Thm_MixedPB_bos_with_alpha_one_is_mes_step
-- name    : MixedPB.bos_with_alpha_one_is_mes_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:20:37.995296+00:00
-- url     : https://prove2.me/theorems/ffbe8708-86da-5366-81fb-85ed5301154a
-- title:
--   BOS with $\alpha = 1$ is an MES step
-- statement:
--   With $\alpha=1$, a step of [BOS](p2m:definition/67e20ec8-5a6f-5783-b8cf-bac283ac8c28) is exactly a step of the Method of Equal Shares with cost satisfaction (Appendix E).
--
--   Let $b$ be voter budgets, $S$ the selected set, $p$ a project, and $\rho\in\mathbb R$. Write $(S,b)$ for the corresponding MES state. Then:
--
--   1. $p$ is $(1,\rho)$-affordable for BOS if and only if $\rho$ is an MES payment rate for $p$ under cost satisfaction:
--   $$
--   c(p)=\sum_{i\in N_p}\min\bigl(b_i,\ \rho\, c(p)\bigr),\qquad \rho\ge0.
--   $$
--   2. The BOS budget update coincides with the MES update:
--   $$
--   \max\bigl(0,\ b_i-\rho\, c(p)\bigr)=b_i-\min\bigl(b_i,\ \rho\, c(p)\bigr)\quad(i\in N_p),
--   $$
--   and budgets of non-supporters are unchanged under both rules.
--   3. Both rules add $p$ to the selected set.
--
--   So BOS extends MES by additionally allowing voters to be offered only a fraction $\alpha<1$ of a project's cost. When BOS buys a project with $\alpha=1$, it behaves exactly like MES. This makes precise the paper's description of BOS as "based on MES".
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E, paragraph 'Method of Equal Shares with Bounded Overspending' ('a new rule that is based on MES'; (alpha,rho)-affordability and update b_i = max(0, b_i - rho c(p)))

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

open MixedPB

namespace MixedPB

theorem bos_with_alpha_one_is_mes_step {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (S : Finset P) (b : Fin n → ℝ) (p : P) (ρ : ℝ) :
    (BOSAffordable I b p 1 ρ ↔ MESRate I I.cost ⟨S, b⟩ p ρ) ∧
    bosUpdate I b p ρ = (mesNext I I.cost ⟨S, b⟩ p ρ).remaining ∧
    insert p S = (mesNext I I.cost ⟨S, b⟩ p ρ).chosen := by sorry

end MixedPB
