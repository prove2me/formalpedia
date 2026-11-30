-- Prove2me | Theorems.hex_fc.hex_14.Thm_OnlineRealSampling_Exact_Aux_online_exact
-- name    : OnlineRealSampling.Exact.Aux.online_exact
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:58.544142+00:00
-- url     : https://prove2.me/theorems/fc141bcb-a833-53d1-ab8b-c6700375579f
-- title:
--   Exactness of Algorithm 2
-- statement:
--   Let $\mathrm{env}$ map an external seed $\xi$ and a public history to valid CDF oracles. For every fixed $\xi$, parameter $\epsilon$ and $n$, the first $n$ iterations of Algorithm 2 halt almost surely, and for every $xs=[x_1,\dots,x_n]$
--
--   $$\Pr\big[(X_1,\dots,X_n)=xs\big]=\prod_{i=1}^{n}f_i(x_i),$$
--
--   where $f_i$ is the mass function of the oracle chosen after the history $[x_1,\dots,x_{i-1}]$. So each output has exactly the requested law conditionally on the history.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Theorem 1.2 and its proof, p. 15

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- Exactness of Algorithm 2 (Theorem 1.2, first clause, any `ε`): for a fixed external seed,
the first `n` iterations halt almost surely and output `xs` with probability `∏ f_i(x_i)`. -/
theorem online_exact (w : ℕ) (ε : ℝ) (Ξ : Type) (env : Ξ → List ℕ → CDFOracle)
    (hv : ∀ ξ h, (env ξ h).Valid) (ξ : Ξ) (n : ℕ) :
    coinMeasure {ω | outputs w ε env ξ ω n = none} = 0 ∧
      ∀ xs : List ℕ, xs.length = n →
        coinMeasure {ω | outputs w ε env ξ ω n = some xs} =
          ∏ i ∈ Finset.range n, ENNReal.ofReal (pmf (env ξ (xs.take i)).F (xs.getD i 0)) := by sorry
end OnlineRealSampling.Exact.Aux
