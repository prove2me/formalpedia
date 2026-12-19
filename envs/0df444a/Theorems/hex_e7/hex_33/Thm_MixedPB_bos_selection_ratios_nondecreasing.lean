-- Prove2me | Theorems.hex_e7.hex_33.Thm_MixedPB_bos_selection_ratios_nondecreasing
-- name    : MixedPB.bos_selection_ratios_nondecreasing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:18:44.274339+00:00
-- url     : https://prove2.me/theorems/e7338cdf-5cf7-5390-9ae0-85fb434797bc
-- title:
--   BOS: the ratios $\rho/\alpha$ of bought projects are nondecreasing
-- statement:
--   In the adapted Method of Equal Shares with Bounded Overspending (BOS, Appendix E), the ratios $\rho/\alpha$ of successively bought projects never decrease.
--
--   Let $b=(b_i)_{i\in N}$ be nonnegative voter budgets and $S$ the current selected set. Suppose BOS buys a project $p$ that fits into the remaining budget $B-c(S)$ and is $(\alpha,\rho)$-affordable, meaning
--   $$
--   \alpha\,c(p)=\sum_{i\in N_p}\min\big(b_i,\ \alpha\rho\, c(p)\big),\qquad 0<\alpha\le1,\ \rho\ge0,
--   $$
--   with $\rho/\alpha$ minimal among all projects fitting into $B-c(S)$ and all their affordability parameters. Let $b'$ be the budgets after the purchase, where each supporter of $p$ is charged $\rho\,c(p)$ and truncated at $0$. Let $q$ be any project fitting into $B-c(S\cup\{p\})$ that is $(\alpha',\rho')$-affordable with respect to $b'$. Then
--   $$
--   \frac{\rho}{\alpha}\ \le\ \frac{\rho'}{\alpha'}.
--   $$
--
--   Consequently, along every BOS run the sequence of ratios $\rho/\alpha$ of the bought projects is nondecreasing. This is the BOS counterpart of the facts that MES's $\rho$ values and Seq-Phragmén's purchase times are nondecreasing.
--
--   **Formalization Note** The statement compares two consecutive steps of `BOSRun`. The step at $p$ is given by its affordability, its $(\alpha,\rho)$-affordability, and its minimality hypothesis. The next step is given by a project $q$ that fits after adding $p$ and is affordable under `bosUpdate I b p ρ`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Adapting Other Rules: Method of Equal Shares with Bounded Overspending, after Papasotiropoulos et al. 2025); monotonicity of the selection ratio rho/alpha along a run.

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_selection_ratios_nondecreasing {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (b : Fin n → ℝ) (S : Finset P) (p q : P)
    (α ρ α' ρ' : ℝ) (hb : ∀ i, 0 ≤ b i)
    (haff : AffordableAt I B S p) (hbos : BOSAffordable I b p α ρ)
    (hmin : ∀ r α'' ρ'', AffordableAt I B S r → BOSAffordable I b r α'' ρ'' →
      ρ / α ≤ ρ'' / α'')
    (haff' : AffordableAt I B (insert p S) q)
    (hbos' : BOSAffordable I (bosUpdate I b p ρ) q α' ρ') :
    ρ / α ≤ ρ' / α' := by sorry

end MixedPB
