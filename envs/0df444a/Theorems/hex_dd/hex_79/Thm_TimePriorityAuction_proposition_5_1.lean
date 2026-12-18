-- Prove2me | Theorems.hex_dd.hex_79.Thm_TimePriorityAuction_proposition_5_1
-- name    : TimePriorityAuction.proposition_5_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:19:04.766969+00:00
-- url     : https://prove2.me/theorems/dd79ec61-cd9d-5b2f-8f80-7ffab73b3e57
-- title:
--   Proposition 5.1 — intensive margin: on some [0, T̄) a unique interior type-symmetric equilibrium exists, effort falls and revenue rises in T
-- statement:
--   Proposition 5.1 (arXiv:2512.10094v3, pp. 17-18). Suppose that user costs are linear ($Ck$, $C>0$) and contribute to platform revenue ($V-Nu_l^*$). For any numbers $n_w\ge1$ of winners and $n_l\ge1$ of losers with $N=n_w+n_l\ge3$, and $V,\lambda>0$, there is $\bar T>0$ such that for every $T\in[0,\bar T)$ the multi-winner continuation game has a unique interior type-symmetric equilibrium $(k_l^*(T),k_w^*(T))$; on $[0,\bar T)$ total effort $n_wk_w^*+n_lk_l^*$ is strictly decreasing and platform revenue $V-Nu_l^*$ strictly increasing in $T$.
--
--   Differences from the source:
--   - reading: 'there exists a range of time advantage sizes' → an interval [0, T̄) with T̄ > 0; reason: the paragraph before the proposition: 'there exists an interval [0, T̄) such that if T ∈ [0, T̄), a unique type-symmetric equilibrium exists' (p. 17)
--   - reading: 'reduces total effort and raises platform revenue' → StrictAntiOn and StrictMonoOn on [0, T̄); reason: the proof shows K'(T) < 0 and u_l'(T) < 0 near 0 (PDF 43-44)
--   - reading: 'user costs are linear and contribute to platform revenue' → cost C·k with C > 0; platform revenue V − N·u*_l (mwLoserValue); reason: the paper's revenue formula 'sequencer revenue V − N u_l' (PDF 43) and Section 4's R*_A = V − N u*_l (p. 15)
--   - encoding: Tullock ratio k_i/(k_i + Σ k_{-i}) undefined when all efforts are 0 → Lean's x/0 = 0 in every payoff ratio; reason: the all-zero profile is never an equilibrium under this convention (a deviation to small k > 0 is profitable), so the equilibria are those of the paper
-- source:
--   arXiv:2512.10094v3, Proposition 5.1, pp. 17-18

import Mathlib
import Definitions.hex_67.hex_62.Def_TimePriorityAuction_IsPureNE
import Definitions.hex_86.hex_0c.Def_TimePriorityAuction_gspPayoff
import Definitions.hex_c1.hex_33.Def_TimePriorityAuction_mwPayoff

set_option autoImplicit false

namespace TimePriorityAuction

/-- **Proposition 5.1** (arXiv:2512.10094v3, pp. 17-18). With linear costs that contribute to
platform revenue (revenue `V − N u*_l`), for any numbers `nw ≥ 1` of winners and `nl ≥ 1` of
losers (`N = nw + nl ≥ 3`) there is `T̄ > 0` such that for every time advantage `T ∈ [0, T̄)` the
multi-winner continuation game has a unique interior type-symmetric equilibrium
`(k*_l(T), k*_w(T))`, and on `[0, T̄)` total effort `nw k*_w + nl k*_l` is strictly decreasing and
platform revenue `V − N u*_l` strictly increasing in `T`. Atoms: (exists), (effort), (revenue). -/
theorem proposition_5_1 (nw nl : ℕ) (hnw : 1 ≤ nw) (hnl : 1 ≤ nl) (hN : 3 ≤ nw + nl)
    (V C lam : ℝ) (hV : 0 < V) (hC : 0 < C) (hlam : 0 < lam) :
    ∃ Tbar : ℝ, 0 < Tbar ∧ ∃ kl kw : ℝ → ℝ,
      (∀ T ∈ Set.Ico 0 Tbar,
        0 < kl T ∧ 0 < kw T ∧ IsTSNE nw nl V C lam T (kl T) (kw T) ∧
        ∀ a b : ℝ, 0 < a → 0 < b → IsTSNE nw nl V C lam T a b → a = kl T ∧ b = kw T) ∧
      StrictAntiOn (fun T => (nw : ℝ) * kw T + (nl : ℝ) * kl T) (Set.Ico 0 Tbar) ∧
      StrictMonoOn
        (fun T => V - ((nw + nl : ℕ) : ℝ) * mwLoserValue nw nl V C lam T (kl T) (kw T))
        (Set.Ico 0 Tbar) := by sorry

end TimePriorityAuction
