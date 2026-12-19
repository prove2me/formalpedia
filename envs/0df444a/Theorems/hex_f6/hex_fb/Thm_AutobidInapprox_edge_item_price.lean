-- Prove2me | Theorems.hex_f6.hex_fb.Thm_AutobidInapprox_edge_item_price
-- name    : AutobidInapprox.edge_item_price
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:53:16.382421+00:00
-- url     : https://prove2.me/theorems/f6fbb9ff-78da-5812-b9f9-22903d5ee383
-- title:
--   Table 4: the edge item costs $1$ iff some $m_{e,\sigma}=M$, else at most $(1+\varepsilon)/M$
-- statement:
--   This is the interaction of the edge autobidder in Table 4 of the paper.
--
--   Fix an edge $e$. The edge autobidder values the edge item at $1+\varepsilon$ and uses a multiplier $m_E\ge1$. The $|\Sigma|$ autobidders associated with the multipliers $\{m_{e,\sigma}\}_{\sigma\in\Sigma}$ value it at $1/M$. Assume $\varepsilon>0$, $M\ge1+\varepsilon$, $\Sigma\ne\emptyset$, and
--   $$m_{e,\sigma}\in[1,1+\varepsilon]\cup\{M\}\qquad\text{for every }\sigma\in\Sigma,$$
--   which is guaranteed in equilibrium by (6). Then:
--
--   1. the edge autobidder strictly outbids every competitor, $m_{e,\sigma}/M<m_E(1+\varepsilon)$, so it always secures the edge item;
--   2. if $m_{e,\sigma}=M$ for some $\sigma$, the highest competing bid, which is the price it pays, is $\max_\sigma m_{e,\sigma}/M=1$;
--   3. otherwise the price is at most $(1+\varepsilon)/M$.
--
--   This is how "the satisfaction of the edge constraint associated with $e\in E$ is encoded in the price paid by the corresponding autobidder". It justifies the term $\sum_{e}\bigvee_\sigma(m_{e,\sigma}=M)+|E|(1+\varepsilon)/M$ in the revenue bound (7).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3.3, 'The edge autobidders' paragraph and Table 4 (pp. 14-15), with (6)

import Mathlib

namespace AutobidInapprox

/-- **The edge item of Table 4** (arXiv:2602.09110v1, p. 14). The edge autobidder (multiplier
`m_E ≥ 1`) values the edge item `1 + ε`, and the `|Σ|` autobidders with multipliers
`m_{e,σ} ∈ [1, 1+ε] ∪ {M}` value it `1/M`, where `M ≥ 1 + ε`. Then the edge autobidder strictly
outbids everybody, and the highest competing bid `max_σ m_{e,σ}/M` (the price it pays) equals `1`
if some `m_{e,σ} = M` and is at most `(1+ε)/M` otherwise. -/
theorem edge_item_price {L : Type} [Fintype L] [Nonempty L] (ε M mE : ℝ) (hε : 0 < ε)
    (hM : 1 + ε ≤ M) (hmE : 1 ≤ mE) (c : L → ℝ)
    (hc : ∀ σ, (1 ≤ c σ ∧ c σ ≤ 1 + ε) ∨ c σ = M) :
    (∀ σ, c σ * (1 / M) < mE * (1 + ε)) ∧
    ((∃ σ, c σ = M) → Finset.univ.sup' Finset.univ_nonempty (fun σ => c σ * (1 / M)) = 1) ∧
    ((∀ σ, c σ ≠ M) →
      Finset.univ.sup' Finset.univ_nonempty (fun σ => c σ * (1 / M)) ≤ (1 + ε) / M) := by sorry

end AutobidInapprox
