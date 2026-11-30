-- Prove2me | Theorems.hex_fa.hex_b5.Thm_OnlineRealSampling_Exact_Aux_sample_kernel
-- name    : OnlineRealSampling.Exact.Aux.sample_kernel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:59.030293+00:00
-- url     : https://prove2.me/theorems/fab50a9c-751f-5d9d-92c8-ac4a0846c4db
-- title:
--   Markov kernel of one Sample step
-- statement:
--   Let $F$ have a valid oracle, $1\le M\le\Delta$, and $Z$ uniform on $\{0,\dots,M-1\}$ independent of the fair bits. There are weights $q(x,m')\ge0$, vanishing unless $1\le m'\le\Delta$, with $\sum_{m'}q(x,m')=f(x)$ for every $x$, such that for every family $G(x,m',z',\cdot)$ of measurable functions of a bit sequence,
--
--   $$\mathbb E\Big[G\big(X,M',Z',(B_{T+j})_{j\ge1}\big)\Big]=\sum_{x}\sum_{m'}q(x,m')\,\mathbb E\big[G(x,m',Z'',B')\big],$$
--
--   where on the right $Z''$ is uniform on $\{0,\dots,m'-1\}$ and $B'$ is an independent fair bit sequence, and the left side is restricted to the (almost sure) event that Sample halts. In words: conditionally on $(X,M')$, the recycled $Z'$ is uniform and independent of the unread fair bits, which are again fair.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Propositions 5.3 and 5.4, proof of Proposition 6.1, pp. 9–14

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- Markov kernel form of one `Sample` step: the output `X`, the recycled state `(Z', M')` and the
unread fair bits; conditionally on `(X, M')`, `Z'` is uniform and independent of the unread bits,
which are again fair. -/
theorem sample_kernel (w : ℕ) (O : CDFOracle) (hO : O.Valid) (M Δ : ℕ) (hM : 1 ≤ M)
    (hMΔ : M ≤ Δ) :
    ∃ q : ℕ → ℕ → ℝ≥0∞,
      (∀ x m', q x m' ≠ 0 → 1 ≤ m' ∧ m' ≤ Δ) ∧
      (∀ x, ∑' m', q x m' = ENNReal.ofReal (pmf O.F x)) ∧
      ∀ G : ℕ → ℕ → ℕ → (ℕ → Bool) → ℝ≥0∞, (∀ x m' z', Measurable (G x m' z')) →
        ∫⁻ p, (match sampleOn w O.toOracleAccess M Δ p with
            | none => 0
            | some out => G out.X out.M' out.Z' (fun j => p.2 (out.T + j))) ∂(stepMeasure M) =
          ∑' x, ∑' m', q x m' * ∫⁻ p, G x m' p.1 p.2 ∂(stepMeasure m') := by sorry
end OnlineRealSampling.Exact.Aux
