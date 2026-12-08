-- Prove2me | Theorems.hex_f1.hex_94.Thm_NoLowDegTest_lemma_3_13
-- name    : NoLowDegTest.lemma_3_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:50:08.278897+00:00
-- url     : https://prove2.me/theorems/f1949aa4-63bf-51c3-a7a3-6c3828134903
-- title:
--   Lemma 3.13 — the Haar mass of the $\varepsilon$-neighbourhood of flat states is $\le2e^{-c_\varepsilon n}$
-- statement:
--   Let $P_{\mathrm{flat}}=\{n^{-1/2}\sum_je^{i\theta_j}|j\rangle:\theta_j\in\mathbb R\}$. For every fixed $\varepsilon<1-\pi/4$ there exist $c_\varepsilon>0$ and $n_\varepsilon$ such that for all $n\ge n_\varepsilon$,
--   $$\Pr_{|\psi\rangle\sim\mathrm{Haar}}\Big[\max_{|\theta\rangle\in P_{\mathrm{flat}}}|\langle\psi|\theta\rangle|^2\ge1-\varepsilon\Big]\le2e^{-c_\varepsilon n}.$$
--
--   Differences from the source:
--   - encoding: max over P_flat of |⟨ψ|θ⟩|² ≥ 1 − ε → ∃ θ ∈ ℝ^n with |⟨ψ|θ⟩|² ≥ 1 − ε; reason: the maximum is attained (it equals (n^{−1/2} Σ_i |α_i|)²), so the events coincide
-- source:
--   Alrabiah, Arunachalam, Grewal and Wright, arXiv:2608.00265v1, Lemma 3.13, p. 14

import Mathlib
import Definitions.hex_97.hex_e8.Def_NoLowDegTest_Basic
import Definitions.hex_66.hex_1e.Def_NoLowDegTest_Haar

set_option autoImplicit false

open Matrix ComplexOrder MeasureTheory

namespace NoLowDegTest

/-- Lemma 3.13, arXiv:2608.00265v1, p. 14: with `P_flat = {n^{-1/2} ∑_j e^{iθ_j}|j⟩ : θ_j ∈ ℝ}`, for
every fixed `ε < 1 − π/4` there exist `c_ε > 0` and `n_ε` such that for all `n ≥ n_ε`,
`Pr_{|ψ⟩∼Haar}[max_{|θ⟩∈P_flat} |⟨ψ|θ⟩|² ≥ 1 − ε] ≤ 2e^{−c_ε n}`. -/
theorem lemma_3_13 (ε : ℝ) (hε : ε < 1 - Real.pi / 4) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      haarState (Fin n) {ψ | ∃ θ : Fin n → ℝ, 1 - ε ≤ ‖braket ψ (flatState θ)‖ ^ 2} ≤
        ENNReal.ofReal (2 * Real.exp (-(c * n))) := by sorry

end NoLowDegTest
