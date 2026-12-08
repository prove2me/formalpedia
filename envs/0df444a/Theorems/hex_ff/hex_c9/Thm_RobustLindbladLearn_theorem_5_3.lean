-- Prove2me | Theorems.hex_ff.hex_c9.Thm_RobustLindbladLearn_theorem_5_3
-- name    : RobustLindbladLearn.theorem_5_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:21.248735+00:00
-- url     : https://prove2.me/theorems/ffc992b0-b4d3-5e87-91a9-5e2262327d08
-- title:
--   Theorem 5.3 — learning a valid k-local Lindblad generator with ‖L̂ − L‖⋄ ≤ ε⋄ from Õ_k(ᾱ²n^{2k}ε⋄^{−2}log(n/δ)) samples; sparse and coefficient-local branches
-- statement:
--   Theorem 5.3 (Learning a valid k-local Lindblad generator), arXiv:2606.23652v2, pp. 35–36. Fix k ≥ 1. There is C (depending only on k) such that for every n ≥ 1, supplied ᾱ > 0 and ε⋄, δ ∈ (0, 1): (generic) there is a nonadaptive product-Pauli protocol with N ≤ C ᾱ² n^{2k} ε⋄^{−2} log(2n/δ) (log(2 + ᾱn/ε⋄))^C samples and at most C (log(2 + ᾱn/ε⋄))^C distinct times in [0, (4ᾱk)^{−1}], whose output L̂ is always a valid k-local Lindblad generator (it admits a local-positive k-local decomposition), obtained from estimated local coefficient sums by a straight-line real-RAM program of at most C (n log(2 + n/ε⋄) log(2 + ᾱ + 1/ᾱ))^C operations (polynomial time for fixed k; it returns the fitted point (h̃, X) of the projection (64), and L̂ = L_{h̃, A(X)}), such that for every L = L_{h,G} with a local-positive k-local decomposition of weighted strength at most ᾱ, Pr[‖L̂ − L‖_⋄ ≤ ε⋄] ≥ 1 − δ; (sparse) for every supplied r⋄ ≥ 1 the same holds (valid output, polylogarithmically many times, the same polynomial-time straight-line postprocessing) with N ≤ C ᾱ² r⋄² n² ε⋄^{−2} log(2n/δ) (log(2 + ᾱnr⋄/ε⋄))^C (50) for every such L for which some τ > 0 has r_τ ≤ r⋄ and β_τ ≤ ε⋄/(16n·4^k); (coefficient-local) for every supplied g > 0 and r⋄ ≥ 1 there is a protocol with N ≤ C g² r⋄² n² ε⋄^{−2} log(2n/δ) (log(2 + gnr⋄/ε⋄))^C samples and times in [0, (8gk)^{−1}] whose output is always a coefficient-local generator (not necessarily a sum of positive local blocks) with Pr[‖L̂ − L‖_⋄ ≤ ε⋄] ≥ 1 − δ for every coefficient-local L with ‖χ‖_{loc,1} ≤ g and some τ > 0 with r_τ ≤ r⋄, β_τ ≤ ε⋄/(16n·4^k).
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - encoding: diamond norm ‖·‖⋄ → the published diamond (supremum of ‖(T ⊗ id)(X)‖₁/‖X‖₁ with an ancilla of the system dimension); reason: an ancilla of the system dimension attains the completely bounded trace norm; same value
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - reading: "the projection … and the remaining classical postprocessing run in polynomial time" (fixed k) → the output is L_{h̃,A(X)} of a point decoded from a straight-line unit-cost real-RAM program of length ≤ C (n log(2 + n/ε⋄) log(2 + ᾱ + 1/ᾱ))^C applied to estimated local coefficient sums; reason: polynomial in n and the input size (bits of ᾱ, ε⋄); S7
--   - encoding: valid k-local Lindblad generator; coefficient-local generator → IsValidK k (local-positive decomposition); genHG x with CoeffLocal k x; reason: definitions p. 11
--   - reading: coefficient-local branch "for the broader coefficient-local model of Theorem 4.6" → hypotheses ‖χ‖_{loc,1} ≤ g and r_τ ≤ r⋄, β_τ ≤ ε⋄/(16n·4^k) for some τ; reason: the hypotheses the proof feeds into Theorem 4.6's coefficient-local branch (p. 62; also Section 9)
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Theorem 5.3, pp. 35–36

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Theorem 5.3 (Learning a valid k-local Lindblad generator), arXiv:2606.23652v2, pp. 35–36. Fix
`k ≥ 1`. There is `C` (depending only on `k`) such that for every `n ≥ 1`, supplied `ᾱ > 0` and
`ε⋄, δ ∈ (0, 1)`:
(generic) there is a nonadaptive product-Pauli protocol with
`N ≤ C ᾱ² n^{2k} ε⋄^{−2} log(2n/δ) (log(2 + ᾱn/ε⋄))^C` samples and at most
`C (log(2 + ᾱn/ε⋄))^C` distinct times in `[0, (4ᾱk)^{−1}]`, whose output `L̂` is always a valid
`k`-local Lindblad generator (it admits a local-positive `k`-local decomposition), obtained from
estimated local coefficient sums by a straight-line real-RAM program of at most
`C (n log(2 + n/ε⋄) log(2 + ᾱ + 1/ᾱ))^C` operations (polynomial time for fixed `k`; it returns the fitted point
`(h̃, X)` of the projection (64), and `L̂ = L_{h̃, A(X)}`), such that for every `L = L_{h,G}` with a
local-positive `k`-local decomposition of weighted strength at most `ᾱ`,
`Pr[‖L̂ − L‖_⋄ ≤ ε⋄] ≥ 1 − δ`;
(sparse) for every supplied `r⋄ ≥ 1` the same holds (valid output, polylog many times, the same polynomial-time straight-line postprocessing) with
`N ≤ C ᾱ² r⋄² n² ε⋄^{−2} log(2n/δ) (log(2 + ᾱnr⋄/ε⋄))^C` (50) for every such `L` for which some
`τ > 0` has `r_τ ≤ r⋄` and `β_τ ≤ ε⋄/(16n·4^k)`;
(coefficient-local) for every supplied `g > 0` and `r⋄ ≥ 1` there is a protocol with
`N ≤ C g² r⋄² n² ε⋄^{−2} log(2n/δ) (log(2 + gnr⋄/ε⋄))^C` samples and times in `[0, (8gk)^{−1}]`
whose output is always a coefficient-local generator (not necessarily a sum of positive local
blocks) with `Pr[‖L̂ − L‖_⋄ ≤ ε⋄] ≥ 1 − δ` for every coefficient-local `L` with `‖χ‖_{loc,1} ≤ g`
and some `τ > 0` with `r_τ ≤ r⋄`, `β_τ ≤ ε⋄/(16n·4^k)`. -/
theorem theorem_5_3 (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ abar ε δ : ℝ, 0 < abar → 0 < ε → ε < 1 →
      0 < δ → δ < 1 →
      (∃ P : Protocol n (SOp n),
        P.TimesIn (4 * abar * k)⁻¹ ∧
        (P.N : ℝ) ≤ C * abar ^ 2 * (n : ℝ) ^ (2 * k) / ε ^ 2 * Real.log (2 * n / δ) *
          (Real.log (2 + abar * n / ε)) ^ C ∧
        (P.numTimes : ℝ) ≤ C * (Real.log (2 + abar * n / ε)) ^ C ∧
        (∀ ρ, IsValidK k (P.output ρ)) ∧
        (∃ (yest : P.Record → Arr n) (prog : List Instr),
          (prog.length : ℝ) ≤ C * ((n : ℝ) * Real.log (2 + n / ε) * Real.log (2 + abar + 1 / abar)) ^ C ∧
          ∀ ρ, P.output ρ = (decPoint (runSLP prog (encArr k (yest ρ)))).gen k) ∧
        ∀ D : Decomp n, alphaD k D ≤ abar →
          1 - δ ≤ succProb P (genK k D) (fun Lh => diamond (Lh - genK k D) ≤ ε)) ∧
      (∀ rd : ℝ, 1 ≤ rd →
        ∃ P : Protocol n (SOp n),
          P.TimesIn (4 * abar * k)⁻¹ ∧
          (P.N : ℝ) ≤ C * abar ^ 2 * rd ^ 2 * (n : ℝ) ^ 2 / ε ^ 2 * Real.log (2 * n / δ) *
            (Real.log (2 + abar * n * rd / ε)) ^ C ∧
          (P.numTimes : ℝ) ≤ C * (Real.log (2 + abar * n * rd / ε)) ^ C ∧
          (∀ ρ, IsValidK k (P.output ρ)) ∧
          (∃ (yest : P.Record → Arr n) (prog : List Instr),
            (prog.length : ℝ) ≤ C * ((n : ℝ) * Real.log (2 + n / ε) * Real.log (2 + abar + 1 / abar)) ^ C ∧
            ∀ ρ, P.output ρ = (decPoint (runSLP prog (encArr k (yest ρ)))).gen k) ∧
          ∀ D : Decomp n, alphaD k D ≤ abar → ∀ τ : ℝ, 0 < τ → rT k (chi (genK k D)) τ ≤ rd →
            betaT k (chi (genK k D)) τ ≤ ε / (16 * n * 4 ^ k) →
            1 - δ ≤ succProb P (genK k D) (fun Lh => diamond (Lh - genK k D) ≤ ε)) ∧
      (∀ g rd : ℝ, 0 < g → 1 ≤ rd →
        ∃ P : Protocol n (SOp n),
          P.TimesIn (8 * g * k)⁻¹ ∧
          (P.N : ℝ) ≤ C * g ^ 2 * rd ^ 2 * (n : ℝ) ^ 2 / ε ^ 2 * Real.log (2 * n / δ) *
            (Real.log (2 + g * n * rd / ε)) ^ C ∧
          (∀ ρ, ∃ x : CoeffArray n, CoeffLocal k x ∧ P.output ρ = genHG x) ∧
          ∀ x : CoeffArray n, CoeffLocal k x → locNormChi k (chi (genHG x)) ≤ g →
            ∀ τ : ℝ, 0 < τ → rT k (chi (genHG x)) τ ≤ rd →
            betaT k (chi (genHG x)) τ ≤ ε / (16 * n * 4 ^ k) →
            1 - δ ≤ succProb P (genHG x) (fun Lh => diamond (Lh - genHG x) ≤ ε)) := by sorry

end RobustLindbladLearn
