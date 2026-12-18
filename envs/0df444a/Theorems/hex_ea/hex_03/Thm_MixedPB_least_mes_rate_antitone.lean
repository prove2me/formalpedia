-- Prove2me | Theorems.hex_ea.hex_03.Thm_MixedPB_least_mes_rate_antitone
-- name    : MixedPB.least_mes_rate_antitone
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:49:46.206667+00:00
-- url     : https://prove2.me/theorems/ea03751a-4200-5e0f-9c4c-189f02d53a8f
-- title:
--   MES prices only rise as budgets shrink
-- statement:
--   **MES prices only rise as budgets shrink.**
--
--   Fix an instance with voters $N=\{1,\dots,n\}$, projects $P$ with costs $\mathrm{cost}(p)$, a utility weight $\mu(p)$, and a project $p$ with supporter set $N_p$. A state $s$ of the Method of Equal Shares assigns each voter $i$ a remaining budget $b_s(i)$. A number $\rho \ge 0$ is an *MES rate* for $p$ in $s$ when
--
--   $$
--   \sum_{i\in N_p} \min\bigl(b_s(i),\ \rho\,\mu(p)\bigr) = \mathrm{cost}(p),
--   $$
--
--   and $\sigma$ is the *least* MES rate when it is an MES rate and no MES rate is smaller.
--
--   Let $s, s'$ be two states with $b_s(i)\ge 0$ and $b_{s'}(i)\le b_s(i)$ for every voter $i$. If $\sigma$ is the least MES rate of $p$ in $s$ and $\rho$ is any MES rate of $p$ in $s'$, then
--
--   $$
--   \sigma \le \rho .
--   $$
--
--   In words: as MES runs and voters' budgets are spent, the price at which a project can be bought never decreases. This monotonicity is used in the paper's analysis of MES (e.g. in the proof of Theorem 1) to argue that a project not affordable at some step cannot become cheaper later.
--
--   **Formalization Note** Uses the platform definitions `MESState`, `MESRate`, `IsLeastMESRate`, and `supporters` from `Definitions.Def_MixedPB_MES`.
-- source:
--   arXiv:2606.23320v2, Section 2 (Method of Equal Shares) and proof of Theorem 1

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

/-- MES prices only rise as budgets shrink: if the remaining budgets in state `s'` are pointwise
at most those in `s` (and those in `s` are nonnegative), then the least MES rate of `p` in `s` is
at most every MES rate of `p` in `s'`. -/
theorem least_mes_rate_antitone {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (s s' : MESState n P) (p : P)
    (hr : ∀ i, 0 ≤ s.remaining i) (hle : ∀ i, s'.remaining i ≤ s.remaining i)
    (σ ρ : ℝ) (hσ : IsLeastMESRate I μ s p σ) (hρ : MESRate I μ s' p ρ) : σ ≤ ρ := by sorry

end MixedPB
