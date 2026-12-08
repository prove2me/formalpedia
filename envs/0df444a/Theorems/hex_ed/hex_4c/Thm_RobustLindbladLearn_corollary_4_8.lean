-- Prove2me | Theorems.hex_ed.hex_4c.Thm_RobustLindbladLearn_corollary_4_8
-- name    : RobustLindbladLearn.corollary_4_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:42.770003+00:00
-- url     : https://prove2.me/theorems/ed4c1e84-aa68-586d-8420-092585a54980
-- title:
--   Corollary 4.8 — thresholding the Theorem 4.6 estimates at λ > ε sandwiches the threshold supports and recovers gapped supports exactly
-- statement:
--   Corollary 4.8 (Thresholding the recovered coefficients), arXiv:2606.23652v2, p. 32. Under the quantifiers, protocol class, resources and hypotheses of Theorem 4.6 (both branches), with probability at least 1 − δ, for both z = χ (indices I°_k) and z = x = (h, G) (Hamiltonian and dissipative coordinates) and every λ > ε: {v : |z_v| > λ + ε} ⊆ {v : |ẑ_v| > λ} ⊆ {v : |z_v| > λ − ε}, and if every nonzero entry of z has absolute value greater than λ + ε, thresholding recovers its exact support {v : |ẑ_v| > λ} = {v : z_v ≠ 0}. These are statements about the initial (pre-projection) estimates.
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(n^k) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - encoding: "Under the hypotheses of Theorem 4.6" → the full statement of Theorem 4.6 (both branches, same resources and estimator) with the sandwich and exact-support event in place of the accuracy event; reason: the corollary is about the same protocol
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Corollary 4.8, p. 32

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Corollary 4.8 (Thresholding the recovered coefficients), arXiv:2606.23652v2, p. 32. Under the
quantifiers, protocol class, resources and hypotheses of Theorem 4.6 (both branches), with
probability at least `1 − δ`, for both `z = χ` (indices `I°_k`) and `z = x = (h, G)` (Hamiltonian
and dissipative coordinates) and every `λ > ε`:
`{v : |z_v| > λ + ε} ⊆ {v : |ẑ_v| > λ} ⊆ {v : |z_v| > λ − ε}`, and if every nonzero entry of `z` has
absolute value greater than `λ + ε`, thresholding recovers its exact support
`{v : |ẑ_v| > λ} = {v : z_v ≠ 0}`. These are statements about the initial (pre-projection)
estimates. -/
theorem corollary_4_8 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ abar r ε δ : ℝ, 0 < abar → 1 ≤ r → 0 < ε → 0 < δ → δ < 1 →
      ∃ P : Protocol n (Arr n × CoeffArray n),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * r ^ 2 / ε ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + abar * r / ε)) ^ C ∧
        P.TotalTimeLE (C * abar * r ^ 2 / ε ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + abar * r / ε)) ^ C) ∧
        (P.numTimes : ℝ) ≤ C * (Real.log (2 + abar * r / ε)) ^ C ∧
        (∀ D : Decomp n, alphaD k D ≤ abar → ∀ τ : ℝ, 0 < τ → rT k (chi (genK k D)) τ ≤ r →
          betaT k (chi (genK k D)) τ ≤ ε / (2 * 4 ^ k) →
          1 - δ ≤ succProb P (genK k D) (fun o => ∀ lam : ℝ, ε < lam → SandArr k lam ε o.1 (chi (genK k D)) ∧
            ExactArr k lam ε o.1 (chi (genK k D)) ∧ SandCoeff k lam ε o.2 (coeffs (genK k D)) ∧
            ExactCoeff k lam ε o.2 (coeffs (genK k D)))) ∧
        ∃ (ν : ℝ) (yest : P.Record → Arr n), 0 < ν ∧ (∀ ρ, P.output ρ = thrInvert k ν (yest ρ)) ∧
          SLPComputes (fun _ : Arr n => True) (encArr k) decChiCoeff (ChiCoeffAgree k) (thrInvert k ν)
            (C * (n : ℝ) ^ k)) ∧
    (∀ (n : ℕ), 1 ≤ n → ∀ g r ε δ : ℝ, 0 < g → 1 ≤ r → 0 < ε → 0 < δ → δ < 1 →
      ∃ P : Protocol n (Arr n × CoeffArray n),
        P.TimesIn (8 * g * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * g ^ 2 * r ^ 2 / ε ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + g * r / ε)) ^ C ∧
        P.TotalTimeLE (C * g * r ^ 2 / ε ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + g * r / ε)) ^ C) ∧
        (P.numTimes : ℝ) ≤ C * (Real.log (2 + g * r / ε)) ^ C ∧
        (∀ x : CoeffArray n, CoeffLocal k x → locNormChi k (chi (genHG x)) ≤ g →
          ∀ τ : ℝ, 0 < τ → rT k (chi (genHG x)) τ ≤ r → betaT k (chi (genHG x)) τ ≤ ε / (2 * 4 ^ k) →
          1 - δ ≤ succProb P (genHG x) (fun o => ∀ lam : ℝ, ε < lam → SandArr k lam ε o.1 (chi (genHG x)) ∧
            ExactArr k lam ε o.1 (chi (genHG x)) ∧ SandCoeff k lam ε o.2 (coeffs (genHG x)) ∧
            ExactCoeff k lam ε o.2 (coeffs (genHG x)))) ∧
        ∃ (ν : ℝ) (yest : P.Record → Arr n), 0 < ν ∧ (∀ ρ, P.output ρ = thrInvert k ν (yest ρ)) ∧
          SLPComputes (fun _ : Arr n => True) (encArr k) decChiCoeff (ChiCoeffAgree k) (thrInvert k ν)
            (C * (n : ℝ) ^ k)) := by sorry

end RobustLindbladLearn
