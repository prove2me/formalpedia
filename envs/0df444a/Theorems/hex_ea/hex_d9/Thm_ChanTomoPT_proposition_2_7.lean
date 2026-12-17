-- Prove2me | Theorems.hex_ea.hex_d9.Thm_ChanTomoPT_proposition_2_7
-- name    : ChanTomoPT.proposition_2_7
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:49.282065+00:00
-- url     : https://prove2.me/theorems/ead9ec41-52a6-5560-b106-cba242275cfe
-- title:
--   Proposition 2.7 — recursive characterization of probabilistic combs
-- statement:
--   Let $n\ge1$. A positive semidefinite operator $X$ is a probabilistic $n$-comb on $(H_0,H_1,\dots,H_{2n-1})$ if and only if there is a probabilistic $(n-1)$-comb $Y$ on $(H_0,\dots,H_{2n-3})$ with $\operatorname{tr}_{H_{2n-1}}(X)\le I_{H_{2n-2}}\otimes Y$.
--
--   Differences from the source:
--   - reading: probabilistic 0-comb (n = 1) undefined → a scalar Y with 0 ≤ Y ≤ 1; reason: consistent with X^{(0)} = 1 in Eq. (5)
--   - encoding: n ≥ 1 and spaces H_0, …, H_{2n−1} → n + 1 for n : ℕ; H_{2j} = ℂ^{a j}, H_{2j+1} = ℂ^{b j}; reason: Lean indexing; arbitrary finite dimensions
-- source:
--   K. Chen, F. Girardi, A. Oufkir, N. Yu, Z. Zhang, Quantum channel tomography: optimal bounds and a Heisenberg-to-classical phase transition, arXiv:2604.17369v2, Proposition 2.7, p. 15

import Mathlib
import Definitions.hex_59.hex_2e.Def_ChanTomoPT_Comb

open Matrix MeasureTheory
open scoped ComplexOrder

namespace ChanTomoPT

/-- **Proposition 2.7** (arXiv:2604.17369v2, Proposition 2.7, p. 15). Let `n ≥ 1`. A positive
semidefinite operator `X` is a probabilistic `n`-comb on `(H_0, H_1, …, H_{2n−1})` if and only if
there is a probabilistic `(n−1)`-comb `Y` on `(H_0, …, H_{2n−3})` with
`tr_{H_{2n−1}}(X) ≤ I_{H_{2n−2}} ⊗ Y`.

The paper's `n ≥ 1` is `n + 1` here; `H_{2j} = ℂ^{a j}`, `H_{2j+1} = ℂ^{b j}` have arbitrary
dimensions. For `n + 1 = 1` a probabilistic `0`-comb is a real scalar `0 ≤ Y ≤ 1` (`X^{(0)} = 1`
in Eq. (5)). The order `≤` is the Löwner order. -/
theorem proposition_2_7 (a b : ℕ → ℕ) (n : ℕ)
    (X : Matrix (CombIdx a b (n + 1)) (CombIdx a b (n + 1)) ℂ) (hX : X.PosSemidef) :
    IsProbComb a b (n + 1) X ↔
      ∃ Y : Matrix (CombIdx a b n) (CombIdx a b n) ℂ, IsProbComb a b n Y ∧
        (idTensorLast a b n Y - trLastOut a b n X).PosSemidef := by sorry

end ChanTomoPT
