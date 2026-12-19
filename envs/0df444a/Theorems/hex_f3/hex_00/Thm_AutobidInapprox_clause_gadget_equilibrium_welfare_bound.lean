-- Prove2me | Theorems.hex_f3.hex_00.Thm_AutobidInapprox_clause_gadget_equilibrium_welfare_bound
-- name    : AutobidInapprox.clause_gadget_equilibrium_welfare_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:36:40.112645+00:00
-- url     : https://prove2.me/theorems/f300573b-a6a1-57f5-8b1e-3571077e17fb
-- title:
--   Clause gadget equilibrium welfare is at most $1+\epsilon+(1+\epsilon)/M+p_C$
-- statement:
--   This theorem is the per-clause, exact-equilibrium form of the final welfare estimate in the proof of Theorem 4.9,
--   $$
--   \frac1T\sum_{t=1}^T\mathrm{LWel}(x^{(t)}) \le |\mathcal C| + \frac1T\sum_{t\in\mathcal T_{\mathrm{sound}}}\sum_{C\in\mathcal C}\bigvee_{(i,\sigma)\in C}\big(m^{(t)}_{i,\sigma}\ge2\big) + |\mathcal C|\,\Theta(\epsilon).
--   $$
--
--   The clause gadget has the clause autobidder $C$, the incumbent clause autobidder and $k\ge0$ active label autobidders, with multiplier cap $M$:
--
--   | | clause item | incumbent clause item |
--   |---|---|---|
--   | clause autobidder $C$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent clause autobidder | $0$ | $1$ |
--   | each active label autobidder | $1/M$ | $0$ |
--
--   **Statement.** Let $\epsilon>0$ and $1+\epsilon<M$, and let $(m,x)$ be an autobidding equilibrium of the gadget (Definition 2.1). Let $p_C$ be the price the clause autobidder pays for its clause item. Then
--   $$
--   \mathrm{LWel}(x) \le 1 + \epsilon + \frac{1+\epsilon}{M} + p_C .
--   $$
--
--   The price $p_C$ is the highest label bid $\max_l m_l/M$. It is at most $1$, and at most $2/M$ when every active label multiplier is below $2$. So a clause none of whose labels is set contributes welfare at most $1+\Theta(\epsilon)$, while the optimum per clause is $2+\epsilon$. This is the source of the gap $2e/(2e-1)$ in Theorem 4.9.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9 (p. 36, last display); Table 5 (p. 15); Definition 2.1 (p. 8)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Per-clause welfare bound at equilibrium** (arXiv:2602.09110v1, proof of Theorem 4.9, p. 36,
last display: `LWel ≤ |𝒞| + (hits) + |𝒞|Θ(ε)`). In every autobidding equilibrium of the clause
gadget (Table 5 with `k` active label autobidders, `1 + ε < M`), the welfare is at most
`1 + ε + (1 + ε)/M + p_C`, where `p_C` is the price the clause autobidder pays for its clause item. -/
theorem clause_gadget_equilibrium_welfare_bound (k : ℕ) (ε M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M)
    (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ)
    (heq : (clauseGadget k ε M).IsEquilibrium m x) :
    (clauseGadget k ε M).welfare x ≤ 1 + ε + (1 + ε) / M + (clauseGadget k ε M).price m 0 0 := by
  sorry

end AutobidInapprox
