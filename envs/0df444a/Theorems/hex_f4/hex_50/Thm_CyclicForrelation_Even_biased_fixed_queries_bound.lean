-- Prove2me | Theorems.hex_f4.hex_50.Thm_CyclicForrelation_Even_biased_fixed_queries_bound
-- name    : CyclicForrelation.Even.biased_fixed_queries_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:15:07.586029+00:00
-- url     : https://prove2.me/theorems/f450368f-03bb-45bd-9d5d-7620ce8798d4
-- title:
--   Biased hard distribution: success $\le \tfrac7{12}+2\varepsilon\sqrt{(q/m)^m/N^{m-1}}$
-- statement:
--   Let $m\ge2$, $0<\varepsilon\le1/8$ with $N\varepsilon^2\ge3$, and fix a list $L$ of at most $q$ queries and any postprocessing $g$ from answer lists to reals. Under the biased hard distribution of the proof of Theorem 4 — uniform shifts $t$, uniform masks $A$, a uniform sign $\sigma$, and independent final signs $B(y)$ with $\Pr[B(y)=b\mid\sigma]=\frac{1+4\varepsilon\sigma b}{2}$ — the probability that $g$ applied to the answers on $L$ is within $\varepsilon$ of $T_{2m}$ satisfies
--   $$\Pr\big[|g(\text{answers})-T_{2m}|\le\varepsilon\big]\le\frac7{12}+2\varepsilon\sqrt{\frac{(q/m)^m}{N^{m-1}}}.$$
--
--   Averaging over the algorithm's private randomness, success probability $2/3$ forces $\frac1{12}\le2\varepsilon\sqrt{(q/m)^m/N^{m-1}}$, which is Eq. (17) and gives Eq. (18).
--
--   **Formalization Note** Unnormalized form: the sum over all seeds $(t,A,B,\sigma)$ of the $B$-weight times the success indicator is bounded by the right side times $2\cdot\#\{(t,A)\}$, the total weight.
-- source:
--   Yuxin Zhang and Changpeng Shao, Exponential quantum-classical query separations for cyclic Forrelation, STOC 2027 submission #333, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/333.pdf, pp. 12–13, Eqs. (15)–(17) (proof of Theorem 4), for a fixed query list.

import Definitions.hex_2c.hex_9e.Def_CyclicForrelation_Even_multiShift

namespace CyclicForrelation.Even

/-- Deterministic core of Eqs. (15)–(17): for a fixed list L of at most q queries and any
postprocessing g, under the biased hard distribution (uniform shifts t, uniform masks A,
uniform σ, and independent B(y) with Pr[B(y) = b | σ] = (1 + 4εσb)/2), the probability that
g(answers) is ε-close to T_{2m} is at most 7/12 + 2ε √((q/m)^m / N^(m-1)).
(Unnormalized: the total weight of all seeds is 2 · #(t, A).) -/
theorem biased_fixed_queries_bound (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (hε8 : ε ≤ 1 / 8) (hεN : 3 ≤ (cubeSize n : ℝ) * ε ^ 2) (q : ℕ)
    (L : List (Fin (2 * m) × Cube n)) (hL : L.length ≤ q) (g : List Bool → ℝ) :
    ∑ ω : (Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool) × (Cube n → Bool) × Bool,
      (∏ y, (1 + 4 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2) *
        (if |g (L.map (fun p => plantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2)) -
            cyclicTrace (plantedTuple ω.1 ω.2.1 ω.2.2.1)| ≤ ε then 1 else 0) ≤
      (7 / 12 + 2 * ε * Real.sqrt (((q : ℝ) / m) ^ m / (cubeSize n : ℝ) ^ (m - 1))) *
        (2 * (Fintype.card ((Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool)) : ℝ)) := by
  sorry

end CyclicForrelation.Even
