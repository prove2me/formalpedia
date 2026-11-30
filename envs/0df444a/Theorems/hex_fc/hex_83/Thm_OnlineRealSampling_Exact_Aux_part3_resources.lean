-- Prove2me | Theorems.hex_fc.hex_83.Thm_OnlineRealSampling_Exact_Aux_part3_resources
-- name    : OnlineRealSampling.Exact.Aux.part3_resources
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:55.424472+00:00
-- url     : https://prove2.me/theorems/fc8379b0-8bc4-5a3f-9b67-0eeeee273bd8
-- title:
--   Theorem 1.2: space, calls, operations
-- statement:
--   There is an absolute constant $K$ such that, for Algorithm 2 with $\epsilon=0$, word size $w\ge1$, any admissible environment with external randomness $\xi\sim\mu$, and every iteration $i\ge1$:
--
--   1. the persistent state after iteration $i$ occupies at most $K\log i$ bits, deterministically;
--   2. the expected temporary space is at most $K(\log i+\mathbb E[\log X_i])$;
--   3. the expected numbers of oracle calls and of big-integer operations are at most $K\,\mathbb E[\log X_i]$;
--   4. the expected largest operand bit length is at most $K(\log i+\mathbb E[\log X_i])$.
--
--   Here $\log x=\ln\max\{x,e\}$.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Theorem 1.2, items 1–4, proof on p. 15

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux

/-- Theorem 1.2, clauses 1–4 (persistent space, temporary space, oracle calls, arithmetic
operations and operand length) for Algorithm 2 with `ε = 0`. -/
theorem part3_resources :
∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (Ξ : Type) [MeasurableSpace Ξ] (μ : Measure Ξ)
        [IsProbabilityMeasure μ] (env : Ξ → List ℕ → CDFOracle), AdmissibleEnv env →
      ∀ i : ℕ, 1 ≤ i →
        (∀ (p : Ξ × (ℕ → Bool)) (r : IterRecord), record w 0 env i p = some r →
          (r.after.bits : ℝ) ≤ K * slog i) ∧
        ∫⁻ p, iterResource w 0 env (fun r => r.usage.space) i p ∂(onlineMeasure μ) ≤
          ENNReal.ofReal K * (ENNReal.ofReal (slog i) +
            ∫⁻ p, logOutput w 0 env i p ∂(onlineMeasure μ)) ∧
        ∫⁻ p, iterResource w 0 env (fun r => r.usage.calls) i p ∂(onlineMeasure μ) ≤
          ENNReal.ofReal K * ∫⁻ p, logOutput w 0 env i p ∂(onlineMeasure μ) ∧
        ∫⁻ p, iterResource w 0 env (fun r => r.usage.ops) i p ∂(onlineMeasure μ) ≤
          ENNReal.ofReal K * ∫⁻ p, logOutput w 0 env i p ∂(onlineMeasure μ) ∧
        ∫⁻ p, iterResource w 0 env (fun r => r.usage.maxBits) i p ∂(onlineMeasure μ) ≤
          ENNReal.ofReal K * (ENNReal.ofReal (slog i) +
            ∫⁻ p, logOutput w 0 env i p ∂(onlineMeasure μ)) := by sorry

end OnlineRealSampling.Exact.Aux
