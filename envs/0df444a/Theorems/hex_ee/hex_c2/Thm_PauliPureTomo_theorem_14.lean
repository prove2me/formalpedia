-- Prove2me | Theorems.hex_ee.hex_c2.Thm_PauliPureTomo_theorem_14
-- name    : PauliPureTomo.theorem_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:09:13.126116+00:00
-- url     : https://prove2.me/theorems/eec231e3-be00-5b0f-b439-dd92ba735e5c
-- title:
--   Theorem 14 — Frobenius distance estimation with nonadaptive Pauli measurements
-- statement:
--   There are absolute constants $C>0$ and $k$ such that for all $n$, $d=2^n$, $\gamma,\delta\in(0,1)$ there is a nonadaptive Pauli measurement scheme, depending only on $(d,\gamma,\delta)$, using at most $C\,d\,(n+\log(2/\gamma)+1)^k\log(2/\delta)/\gamma^2=\tilde O(d\log(1/\delta)/\gamma^2)$ measurements, each a Pauli observable on an independent copy of $\rho$ or of $\sigma$, and an estimator, such that for all $n$-qubit states $\rho,\sigma$ the estimate $\hat D\in\mathbb R$ satisfies
--   $$\big|\hat D-\|\rho-\sigma\|_F\big|\le\gamma$$
--   with failure probability at most $(\gamma/d)^{10}\delta$.
--
--   Differences from the source:
--   - reading: $\tilde O(d\log(1/\delta)/\gamma^2)$, $\gamma$, $\delta$ unconstrained → $\le C2^n(n+\log(2/\gamma)+1)^k\log(2/\delta)/\gamma^2$ with absolute $C,k$, for $\gamma,\delta\in(0,1)$; reason: $\tilde O$ hides polylog factors in $d=2^n$ and $1/\gamma$; $\log(1/\delta)$ stays an explicit factor, read as $\log(2/\delta)>0$; accuracy and failure parameters are in $(0,1)$ as everywhere in the paper
--   - encoding: a (possibly randomized) nonadaptive scheme and an estimate → a probability law (PMF) on (query list, seed) chosen before any measurement, and an estimator of the queries, the seed and the $\pm1$ outcomes; reason: the seed carries the internal randomness (e.g. the coin choosing $X$ or $-Y$, p. 15); outcomes are independent given the queries
-- source:
--   Grewal, Gupta, He, Sen, Singhal, Nearly Time-Optimal Pure State Tomography with Pauli Measurements, arXiv:2601.04444v2, Theorem 14, p. 14 (proof pp. 14–15, 18–23)

import Mathlib
import Definitions.hex_44.hex_3b.Def_PauliPureTomo_rademacherSuccess

set_option autoImplicit false
open scoped BigOperators ComplexConjugate Matrix ComplexOrder ENNReal
open MeasureTheory ProbabilityTheory
noncomputable section

namespace PauliPureTomo
open LindbladTolerant.Testing

/-- Theorem 14 (Frobenius distance estimation), arXiv:2601.04444v2, p. 14: a nonadaptive Pauli
measurement scheme whose law depends only on `(n, γ, δ)`, with `Õ(d log(1/δ)/γ²)` measurements on
fresh copies of `ρ` and `σ` (`≤ C d (n + log(2/γ) + 1)^k log(2/δ)/γ²`), and an estimator with
`|D̂ − ‖ρ − σ‖_F| ≤ γ` except with probability `(γ/d)^{10} δ`, for all states `ρ, σ`. -/
theorem theorem_14 :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ (n : ℕ) (γ δ : ℝ), 0 < γ → γ < 1 → 0 < δ → δ < 1 →
      ∃ (law : PMF (List (Bool × Pauli n) × ℕ))
        (est : List (Bool × Pauli n) → ℕ → List Bool → ℝ),
        (∀ q ∈ law.support, (q.1.length : ℝ) ≤
          C * 2 ^ n * ((n : ℝ) + Real.log (2 / γ) + 1) ^ k * Real.log (2 / δ) / γ ^ 2) ∧
        ∀ ρ σ : Op (Qubits n), IsDensity ρ → IsDensity σ →
          ENNReal.ofReal (1 - (γ / 2 ^ n) ^ 10 * δ) ≤
            pauliPairSuccess law est ρ σ (fun D => |D - hsNorm (ρ - σ)| ≤ γ) := by sorry

end PauliPureTomo
