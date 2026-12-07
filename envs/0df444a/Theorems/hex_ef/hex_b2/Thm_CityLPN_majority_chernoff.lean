-- Prove2me | Theorems.hex_ef.hex_b2.Thm_CityLPN_majority_chernoff
-- name    : CityLPN.majority_chernoff
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:30:55.352227+00:00
-- url     : https://prove2.me/theorems/efb2726d-62ef-5ecc-9844-ebf41a1684c2
-- title:
--   Majority decoding of a noisy bit (Chernoff bound)
-- statement:
--   Setting: all arithmetic is over $\mathbb{F}_2$; a noise sampler $N$ is a finite nonempty coin set with a map to $\mathbb{F}_2$, and $\tau = \Pr[\text{bit} = 1]$ is its rate; all probabilities are uniform averages over finite coin sets. If $\tau \le 1/2$ then for every $k \ge 0$, among $k$ independent noise bits, $$\Pr[\text{at least } k/2 \text{ of the bits are } 1] \le \bigl(\sqrt{4\tau(1-\tau)}\bigr)^{k} \le \exp\bigl(-k(1-2\tau)^2/2\bigr).$$ Ties ($k$ even, exactly $k/2$ ones) count as errors.
-- source:
--   Standard Chernoff bound for majority voting; see A. Blum, A. Kalai, H. Wasserman, Noise-tolerant learning, the parity problem, and the statistical query model, J. ACM 2003, https://arxiv.org/abs/cs/0010022; K. Pietrzak, Cryptography from learning parity with noise, SOFSEM 2012, https://doi.org/10.1007/978-3-642-27660-6_9 (cited by content; internal numbering not checked)

import Mathlib
import Definitions.hex_db.hex_ed.Def_CityLPN

namespace CityLPN

/-- **Majority decoding** (Chernoff bound for `k` independent noise bits of rate `τ ≤ 1/2`).
The probability that at least half of the bits are `1`, so that a majority vote over `k`
noisy copies of a bit can fail, is at most `(4τ(1 - τ))^(k/2) ≤ exp(-k (1 - 2τ)² / 2)`. -/
theorem majority_chernoff (N : Noise) (hτ : N.rate ≤ 1 / 2) (k : ℕ) :
    prob (fun c : Fin k → N.NC => k ≤ 2 * wt (N.vec c)) ≤
        Real.sqrt (4 * N.rate * (1 - N.rate)) ^ k ∧
      Real.sqrt (4 * N.rate * (1 - N.rate)) ^ k ≤
        Real.exp (-(k : ℝ) * (1 - 2 * N.rate) ^ 2 / 2) := by sorry

end CityLPN
