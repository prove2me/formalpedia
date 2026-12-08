-- Prove2me | Theorems.hex_f9.hex_fb.Thm_OneGateComplexity_theorem_3
-- name    : OneGateComplexity.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:44.70498+00:00
-- url     : https://prove2.me/theorems/f9fb8b8c-7f0d-5d6c-9a9a-116c3d5767c8
-- title:
--   Theorem 3 — complexity growth $C_{1/2}(U_T)=\Omega(T/\log T)$ for $2\le T\le D$
-- statement:
--   Take $\epsilon=1/2$. There exist absolute constants $c,a>0$ such that for all $n$ and all $2\le T\le D$, the all-to-all 2-local random circuit $U_T$ satisfies
--   $$\mathbb P\Big[C_\epsilon(U_T)\le c\frac T{\log T}\Big]\le\exp\Big(-a\frac T{n^2}\Big(1+\log\frac DT\Big)\Big).$$
--   Furthermore, for every $C_1>0$ there are constants $c',a'>0$ such that for all $n$ and all $2\le T\le D$ with $T\le C_1n^2$,
--   $$\mathbb P\Big[C_\epsilon(U_T)\le c'\frac T{\log T}\Big]\le\exp(-a'T).$$
--
--   Differences from the source:
--   - reading: exp(−Ω((T/n²)(1 + log(D/T)))) (Ω an unspecified absolute constant) → explicit constant a > 0 quantified before n, T (and V); reason: 'absolute constant' and Ω(·) mean constants independent of n, T and V (p. 3); no prefactor
--   - reading: 'Furthermore, for T = O(n²) the r.h.s. can be improved to exp(−Ω(T))' → for every C₁ > 0 there are constants (depending on C₁) such that for T ≤ C₁n² the bound exp(−a′T) holds; reason: the proof's ℓ = min{T, d} = Θ(T) holds for every fixed C₁ (pp. 18–20, 'a smaller c if necessary'); this implies the literal reading for any one constant
--   - encoding: C_ε(U) ≤ x → (complexity ε U : ℝ≥0∞) ≤ ENNReal.ofReal x with complexity ε U ∈ ℕ∞ the least r such that some product of r two-qubit gates is within operator norm ε (⊤ if none); reason: the least number of gates is attained; for x ≥ 0 the events coincide
--   - encoding: n qubits with at least one pair (n ≥ 2 implicit) → every n : ℕ; reason: for n ≤ 1 there is no pair of qubits, the one-gate law is the zero measure and the claim holds trivially for T ≥ 1; no instance of the source is changed
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Theorem 3, p. 19

import Mathlib
import Definitions.hex_17.hex_39.Def_OneGateComplexity_Circuits

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Theorem 3 (arXiv:2609.17457v1, p. 19), `ε = 1/2`. There exist absolute constants `c, a > 0`
such that for all `n` and `2 ≤ T ≤ D`,
`P[C_ε(U_T) ≤ cT/log T] ≤ exp(−a (T/n²)(1 + log(D/T)))`.
Furthermore, for every `C₁ > 0` there are `c', a' > 0` such that for `2 ≤ T ≤ D` with
`T ≤ C₁ n²`, `P[C_ε(U_T) ≤ c'T/log T] ≤ exp(−a'T)`. -/
theorem theorem_3 :
    (∃ c : ℝ, 0 < c ∧ ∃ a : ℝ, 0 < a ∧ ∀ n T : ℕ, 2 ≤ T → T ≤ Ddim n →
      (circuitLaw n T).real
          {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c * T / Real.log T)} ≤
        Real.exp (-(a * ((T : ℝ) / (n : ℝ) ^ 2 * (1 + Real.log ((Ddim n : ℝ) / T)))))) ∧
    (∀ C₁ : ℝ, 0 < C₁ → ∃ c' : ℝ, 0 < c' ∧ ∃ a' : ℝ, 0 < a' ∧ ∀ n T : ℕ, 2 ≤ T → T ≤ Ddim n →
      (T : ℝ) ≤ C₁ * (n : ℝ) ^ 2 →
        (circuitLaw n T).real
            {ω | (complexity (1 / 2) (circuitU ω) : ℝ≥0∞) ≤ ENNReal.ofReal (c' * T / Real.log T)} ≤
          Real.exp (-(a' * T))) := by sorry

end OneGateComplexity
