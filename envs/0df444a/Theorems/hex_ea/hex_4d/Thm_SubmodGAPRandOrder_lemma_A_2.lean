-- Prove2me | Theorems.hex_ea.hex_4d.Thm_SubmodGAPRandOrder_lemma_A_2
-- name    : SubmodGAPRandOrder.lemma_A_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:21.540261+00:00
-- url     : https://prove2.me/theorems/ea4dde6e-55cd-5e13-aa01-783232349728
-- title:
--   Lemma A.2 — f_n(⌊e^{√2−2} n⌋) ≥ e^{√2−2}(√2 − 1) + o(1)
-- statement:
--   For $t=\lfloor e^{\sqrt2-2}n\rfloor$,
--   $$\frac tn\sum_{\ell=t+1}^{n}\frac1{\ell-1}\Big(1-\sum_{k=t+1}^{\ell-1}\frac1{k-1}\Big)\ge e^{\sqrt2-2}\big(\sqrt2-1\big)+o(1),$$
--   i.e. there is $\varepsilon(n)\to0$ with the left-hand side at least $e^{\sqrt2-2}(\sqrt2-1)-\varepsilon(n)$ for every $n$.
--
--   Differences from the source:
--   - encoding: ≥ c + o(1) (with ≈ 0.23) → ∃ ε : ℕ → ℝ, ε → 0, with left-hand side ≥ c − ε(n) for every n; real division, the n = 0 term is 0; reason: o(1) is any vanishing term; the decimal approximation is not part of the claim
-- source:
--   Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Lemma A.2, p. 19

import Mathlib
import Definitions.hex_b2.hex_af.Def_SubmodGAPRandOrder_Matching
open Filter Topology

namespace SubmodGAPRandOrder

/-- **Lemma A.2** (Klimm and Knaack, Submodular Welfare Maximization with Budget Constraints in the Random-Order Model, arXiv:2606.22520v1, Lemma A.2, p. 19). For `t = ⌊e^{√2−2} n⌋`,
`(t/n) ∑_{ℓ=t+1}^{n} (1/(ℓ−1)) (1 − ∑_{k=t+1}^{ℓ−1} 1/(k−1)) ≥ e^{√2−2}(√2 − 1) + o(1)`.

**Formalization Note.** The left-hand side is `fBound n ⌊e^{√2−2} n⌋` (real division). "`≥ c + o(1)`"
is: there is `ε(n) → 0` with `fBound n ⌊e^{√2−2} n⌋ ≥ c − ε(n)` for every `n`. The decimal
`≈ 0.23` is not part of the statement. -/
theorem lemma_A_2 :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, Real.exp (Real.sqrt 2 - 2) * (Real.sqrt 2 - 1) - ε n ≤
        fBound n ⌊Real.exp (Real.sqrt 2 - 2) * n⌋₊ := by sorry

end SubmodGAPRandOrder
