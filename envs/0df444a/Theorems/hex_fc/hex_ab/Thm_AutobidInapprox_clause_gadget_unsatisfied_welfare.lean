-- Prove2me | Theorems.hex_fc.hex_ab.Thm_AutobidInapprox_clause_gadget_unsatisfied_welfare
-- name    : AutobidInapprox.clause_gadget_unsatisfied_welfare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:44:46.739105+00:00
-- url     : https://prove2.me/theorems/fcab2aef-3810-5f9b-a517-7c2efebeef4a
-- title:
--   An unsatisfied clause gadget has equilibrium welfare at most $1+\epsilon+(3+\epsilon)/M$
-- statement:
--   This theorem is the equilibrium version, for one clause, of the step in the proof of Theorem 4.9 that handles unsatisfied clauses. On a sound round the clause autobidder pays at most $2/M$ for its clause item unless some active label has multiplier at least $2$, and such a clause contributes welfare of only about $1$.
--
--   The clause gadget has the clause autobidder $C$, the incumbent clause autobidder and $k\ge0$ active label autobidders, with multiplier cap $M$:
--
--   | | clause item | incumbent clause item |
--   |---|---|---|
--   | clause autobidder $C$ | $1+\epsilon$ | $(1+\epsilon)/M$ |
--   | incumbent clause autobidder | $0$ | $1$ |
--   | each active label autobidder | $1/M$ | $0$ |
--
--   **Statement.** Let $\epsilon>0$ and $1+\epsilon<M$, and let $(m,x)$ be an autobidding equilibrium of the gadget (Definition 2.1) in which every active label autobidder $l$ has multiplier $m_l<2$. Then
--   $$
--   \mathrm{LWel}(x) \le 1+\epsilon+\frac{3+\epsilon}{M}.
--   $$
--
--   By `clause_gadget_welfare` the optimal welfare of the gadget is $2+\epsilon$, so an unsatisfied clause loses about half of its optimal welfare in every equilibrium. Combined with Feige's bound on the fraction of satisfiable clauses, this per-clause loss yields the factor $2e/(2e-1)$ of Theorem 4.9.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9 (p. 36: p_C ≤ 2/M unless some active label has multiplier ≥ 2, and the last display); Table 5 (p. 15); Definition 2.1 (p. 8)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_36.hex_5c.Def_AutobidInapprox_ClauseGadget

noncomputable section
open Classical

namespace AutobidInapprox

/-- **An unsatisfied clause yields welfare about 1** (arXiv:2602.09110v1, proof of Theorem 4.9,
p. 36: on sound rounds `p_C ≤ 2/M` unless some active label has multiplier at least `2`, and the
last display). In every autobidding equilibrium of the clause gadget (Table 5, `1 + ε < M`) in which
every active label autobidder has multiplier below `2`, the welfare is at most
`1 + ε + (3 + ε)/M`, whereas the optimal welfare of the gadget is `2 + ε`. -/
theorem clause_gadget_unsatisfied_welfare (k : ℕ) (ε M : ℝ) (hε : 0 < ε) (hM : 1 + ε < M)
    (m : Fin (k + 2) → ℝ) (x : Fin (k + 2) → Fin 2 → ℝ)
    (heq : (clauseGadget k ε M).IsEquilibrium m x)
    (hlow : ∀ l : Fin (k + 2), l ≠ 0 → l ≠ 1 → m l < 2) :
    (clauseGadget k ε M).welfare x ≤ 1 + ε + (3 + ε) / M := by
  sorry

end AutobidInapprox
