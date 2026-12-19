-- Prove2me | Theorems.hex_db.hex_8d.Thm_AutobidInapprox_seq_welfare_loss_le_revenue_value_ratio_tight
-- name    : AutobidInapprox.seq_welfare_loss_le_revenue_value_ratio_tight
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T09:55:07.289301+00:00
-- url     : https://prove2.me/theorems/db8d0282-3111-5b53-a251-dce21e74884d
-- title:
--   The sequence value-ratio welfare-loss bound is tight
-- statement:
--   This result shows that the value-ratio welfare-loss bound for autobidding sequences (Definition 4.1) cannot be improved, for any horizon.
--
--   For an auction sequence $(m^{(t)},x^{(t)})_{t=1}^T$ of an instance in which the positive values for each item differ by a factor at most $\rho\ge1$, the refinement of Proposition 2.6 gives
--
--   $$
--   \rho\,\bigl(\mathrm{OPT}-\overline{\mathrm{Wel}}_T\bigr)\le(\rho-1)\,\overline{\mathrm{Rev}}_T,
--   $$
--
--   where $\overline{\mathrm{Wel}}_T$ and $\overline{\mathrm{Rev}}_T$ are the average welfare and average revenue over the $T$ rounds.
--
--   **Claim.** For every cap $M\ge1$, every $\rho\in[1,M]$ and every $T\ge1$, there is a valid instance with two autobidders and two items such that:
--
--   1. it has no reserves and cap $M$;
--   2. its values satisfy the factor-$\rho$ condition;
--   3. it admits a second-price autobidding sequence of length $T$ with slack $\beta=0$ satisfying $\overline{\mathrm{Wel}}_T=1$, $\overline{\mathrm{Rev}}_T=1$ and $\mathrm{OPT}=2-\tfrac1\rho$.
--
--   Consequently,
--
--   $$
--   \rho\,\bigl(\mathrm{OPT}-\overline{\mathrm{Wel}}_T\bigr)=\rho-1=(\rho-1)\,\overline{\mathrm{Rev}}_T .
--   $$
--
--   Together with the single-equilibrium version, this shows that passing from equilibria to sequences does not improve the welfare-loss/revenue trade-off in the worst case.
--
--   **Formalization Note** The sequence is `IsSecondPriceSeq T 0`, the platform's second-price autobidding sequence with zero slack.
-- source:
--   arXiv:2602.09110v1 (Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria), Definition 4.1 (pp. 18-19) with Proposition 2.6 (p. 9) and its proof in Section A.1 (p. 26)

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence

noncomputable section
open Classical

namespace AutobidInapprox

/-- **The sequence value-ratio welfare-loss bound is tight** (Definition 4.1, arXiv:2602.09110v1,
pp. 18-19, with the accounting of Proposition 2.6, p. 9, and Section A.1, p. 26). For every cap `M`,
every `1 ≤ ρ ≤ M` and every number of rounds `T ≥ 1`, there is a valid no-reserve instance with two
autobidders and two items, whose positive values on each item differ by a factor at most `ρ`, and a
second-price autobidding sequence of length `T` (with slack `β = 0`) whose average welfare is `1`,
average revenue is `1`, and whose optimal welfare is `2 - 1/ρ`; hence
`ρ (OPT - Wel_T) = (ρ - 1) Rev_T` holds with equality. -/
theorem seq_welfare_loss_le_revenue_value_ratio_tight (M ρ : ℝ) (hρ1 : 1 ≤ ρ) (hρM : ρ ≤ M)
    (T : ℕ) (hT : 1 ≤ T) :
    ∃ (I : Instance (Fin 2) (Fin 2)) (m : ℕ → Fin 2 → ℝ) (x : ℕ → Fin 2 → Fin 2 → ℝ),
      I.M = M ∧ I.Valid ∧ I.NoReserve ∧ I.IsSecondPriceSeq T 0 m x ∧
      (∀ i i' j, 0 < I.val i j → I.val i' j ≤ ρ * I.val i j) ∧
      I.seqWelfare T x = 1 ∧ I.seqRevenue T m x = 1 ∧ I.optAllocWelfare = 2 - 1 / ρ ∧
      ρ * (I.optAllocWelfare - I.seqWelfare T x) = (ρ - 1) * I.seqRevenue T m x := by
  sorry

end AutobidInapprox
