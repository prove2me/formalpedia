-- Prove2me | Theorems.hex_e1.hex_ef.Thm_OneGateComplexity_theorem_2
-- name    : OneGateComplexity.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:31.921424+00:00
-- url     : https://prove2.me/theorems/e1efe64a-fd72-510a-94de-facccd6f83ce
-- title:
--   Theorem 2 — setwise small-ball estimate for all-to-all 2-local random circuits
-- statement:
--   There exist absolute constants $c_0,a>0$ such that for all $n$, all $1\le T\le D$ and every nonempty finite set $\mathcal V\subset U(N)$ with $\log|\mathcal V|\le c_0T$,
--   $$\mathbb P\Big[\min_{V\in\mathcal V}d_2(U_T,V)\le1\Big]\le\exp\Big(-a\,\frac T{n^2}\Big(1+\log\frac DT\Big)\Big).$$
--   Furthermore, for every $C_1>0$ there are constants $c_2,a'>0$ such that if in addition $T\le C_1n^2$ and $\log|\mathcal V|\le c_2T$, then $\mathbb P[\min_{V\in\mathcal V}d_2(U_T,V)\le1]\le\exp(-a'T)$.
--
--   Differences from the source:
--   - reading: exp(−Ω((T/n²)(1 + log(D/T)))) (Ω an unspecified absolute constant) → explicit constant a > 0 quantified before n, T (and V); reason: 'absolute constant' and Ω(·) mean constants independent of n, T and V (p. 3); no prefactor
--   - reading: 'Furthermore, if T = O(n²) and log|𝒱| = O(T) with sufficiently small proportional constants, the r.h.s. can be improved to exp(−Ω(T))' → for every C₁ > 0 there are c₂, a′ > 0 (depending on C₁) such that T ≤ C₁n² and log|𝒱| ≤ c₂T give the bound exp(−a′T); reason: the proof's ℓ = min{T, d} = Θ(T) holds for every fixed C₁ (pp. 18–19); this implies the literal reading
--   - encoding: min_{V∈𝒱} d₂(U_T, V) ≤ 1 for a nonempty finite 𝒱 → ∃ V ∈ 𝒱, d₂(U_T, V) ≤ 1 (𝒱 : Finset (U(N)), 𝒱.Nonempty); reason: the minimum over a finite nonempty set is attained; same event
--   - encoding: n qubits with at least one pair (n ≥ 2 implicit) → every n : ℕ; reason: for n ≤ 1 there is no pair of qubits, the one-gate law is the zero measure and the claim holds trivially for T ≥ 1; no instance of the source is changed
--   - encoding: P[event] → Measure.real of the event under the product law of the path; reason: Lean convention; the paper's probability space is the product of the one-step laws
-- source:
--   Zhi Li, One Gate at a Time: Complexity Growth in Random Quantum Circuits, arXiv:2609.17457v1, Theorem 2, p. 10

import Mathlib
import Definitions.hex_17.hex_39.Def_OneGateComplexity_Circuits

open Matrix MeasureTheory
open scoped ENNReal

namespace OneGateComplexity

/-- Theorem 2 (arXiv:2609.17457v1, p. 10). There exist absolute constants `c₀, a > 0` such that for
all `n`, all `1 ≤ T ≤ D` and every nonempty finite `𝒱 ⊂ U(N)` with `log |𝒱| ≤ c₀T`,
`P[min_{V ∈ 𝒱} d₂(U_T, V) ≤ 1] ≤ exp(−a (T/n²)(1 + log(D/T)))`.
Furthermore, for every `C₁ > 0` there are `c₂, a' > 0` such that if moreover `T ≤ C₁ n²` and
`log |𝒱| ≤ c₂T`, the right-hand side improves to `exp(−a'T)`. -/
theorem theorem_2 :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ a : ℝ, 0 < a ∧ ∀ n T : ℕ, 1 ≤ T → T ≤ Ddim n →
      ∀ 𝒱 : Finset (UN n), 𝒱.Nonempty → Real.log (𝒱.card : ℝ) ≤ c₀ * T →
        (circuitLaw n T).real {ω | ∃ V ∈ 𝒱, d2 (circuitU ω) (V : Mat n) ≤ 1} ≤
          Real.exp (-(a * ((T : ℝ) / (n : ℝ) ^ 2 * (1 + Real.log ((Ddim n : ℝ) / T)))))) ∧
    (∀ C₁ : ℝ, 0 < C₁ → ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ a' : ℝ, 0 < a' ∧ ∀ n T : ℕ, 1 ≤ T → T ≤ Ddim n →
      (T : ℝ) ≤ C₁ * (n : ℝ) ^ 2 →
      ∀ 𝒱 : Finset (UN n), 𝒱.Nonempty → Real.log (𝒱.card : ℝ) ≤ c₂ * T →
        (circuitLaw n T).real {ω | ∃ V ∈ 𝒱, d2 (circuitU ω) (V : Mat n) ≤ 1} ≤
          Real.exp (-(a' * T))) := by sorry

end OneGateComplexity
