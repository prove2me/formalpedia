-- Prove2me | Theorems.hex_ef.hex_60.Thm_RobustLindbladLearn_theorem_4_6
-- name    : RobustLindbladLearn.theorem_4_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:26:15.642192+00:00
-- url     : https://prove2.me/theorems/ef60c720-840e-5a13-b372-6100ad865bb5
-- title:
--   Theorem 4.6 — support-free learning with a sitewise coefficient tail: ‖χ̂−χ‖_{loc,1}, ‖(2(ĥ−h),Ĝ−G)‖_{loc,1} ≤ ε from Õ_k(ᾱ²r²ε^{−2}log(n/δ)) samples
-- statement:
--   Theorem 4.6 (Support-free learning with a sitewise coefficient tail), arXiv:2606.23652v2, pp. 31–32. Fix k ≥ 1. There is C (depending only on k) such that for every n ≥ 1, supplied ᾱ > 0, r ≥ 1, ε > 0 and δ ∈ (0, 1) there is a nonadaptive product-Pauli protocol (chosen from n, k, ᾱ, r, ε, δ only; neither τ nor coefficient locations are inputs) with (45) N ≤ C ᾱ² r² ε^{−2} log(2n/δ) (log(2 + ᾱr/ε))^C samples, (46) total evolution time ≤ C ᾱ r² ε^{−2} log(2n/δ) (log(2 + ᾱr/ε))^C, at most C (log(2 + ᾱr/ε))^C distinct times, all in [0, (4ᾱk)^{−1}], such that for every generator L with a local-positive k-local decomposition of weighted interaction strength at most ᾱ for which some threshold τ > 0 has r_τ ≤ r and β_τ ≤ ε/(2·4^k), with probability at least 1 − δ the initial estimate χ̂ and the symmetrized estimates (ĥ, Ĝ) (real ĥ, Hermitian Ĝ) satisfy ‖χ̂ − χ‖_{loc,1} ≤ ε, ‖(2(ĥ − h), Ĝ − G)‖_{loc,1} ≤ ε, every independent coefficient has error at most ε, and both estimates have at most C r nonzero entries incident on each site. The output is the thresholded inversion Z^{−1} (with symmetrized Ψ) of estimated local coefficient sums, computed by a straight-line real-RAM program of at most C n^k operations (declared unit-cost model; the cost of processing records and fitting time polynomials is not counted). The same holds for every coefficient-local generator (G ⪰ 0, every nonzero coefficient on at most k sites) given g ≥ ‖χ‖_{loc,1}, with ᾱ replaced by g in (45)–(46) and times in [0, (8gk)^{−1}]. Readings: Õ_k as one constant C with polylog argument ᾱr/ε (resp. gr/ε), log(n/δ) as log(2n/δ).
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: "the protocol" with product-Pauli shots (S3, Assumption 4.4) → existence of a nonadaptive Protocol chosen from the supplied inputs only: N shots with uniformly drawn seeds, each preparing a product Pauli eigenstate, evolving under e^{tL} for one time t and measuring every qubit in a product Pauli basis, outcomes by the Born rule; success probability succProb; reason: the access model of p. 3 and Assumption 4.4; seeds cover the random product-Pauli ensembles; the protocol is fixed before L (S6)
--   - reading: Õ_k(X) sample/time bounds and "polylogarithmically many" times → ≤ C·X·(log(2 + {phi}))^C with one constant C depending only on k, fixed before all other inputs; reason: the paper hides constants depending on k and polylog factors; the polylog argument is the one the proof produces (S4)
--   - reading: log(n/δ) (resp. log(|Ω|/δ), log(1/δ)) → log(2n/δ) (resp. log(2|Ω|/δ), log(2/δ)); reason: at n = 1 and δ → 1 the printed form forces zero samples, which no protocol meets (S5)
--   - encoding: O_k(n^k) classical operations / postprocessing time → a straight-line unit-cost real-RAM program (+, −, ×, ÷, comparison-select) of at most C·{what} instructions computing the stated output map from the estimates (PTM estimates or local coefficient sums), with a fixed register layout; reason: declared machine model S7; the paper counts only coefficient recovery from estimates, not record processing or polynomial fitting
--   - encoding: O_k(r) nonzero entries incident on each site → deg(χ̂) ≤ C r and deg(x̂) ≤ C r with the same constant C; reason: O-constant depends only on k
--   - encoding: coefficient-local Lindblad generator with g ≥ ‖χ‖_{loc,1} → genHG x for x with CoeffLocal k x (real h, G ⪰ 0 on nonidentity strings, nonzero coefficients on ≤ k sites) and locNormChi k (chi (genHG x)) ≤ g; reason: definition p. 11
--   - encoding: "initial estimates χ̂ and symmetrized estimates ĥ, Ĝ" → output (χ̂, x̂) = thrInvert k ν ŷ (thresholding at 2ν, Z^{−1}, Ψ, Re/Hermitian part) of estimated local coefficient sums ŷ; reason: the estimator of the proof; the cost clause is about this map
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Theorem 4.6, pp. 31–32

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost
import Definitions.hex_9e.hex_0b.Def_RobustLindbladLearn_Protocol

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Theorem 4.6 (Support-free learning with a sitewise coefficient tail), arXiv:2606.23652v2,
pp. 31–32. Fix `k ≥ 1`. There is `C` (depending only on `k`) such that for every `n ≥ 1`, supplied
`ᾱ > 0`, `r ≥ 1`, `ε > 0` and `δ ∈ (0, 1)` there is a nonadaptive product-Pauli protocol (chosen
from `n, k, ᾱ, r, ε, δ` only; neither `τ` nor coefficient locations are inputs) with
(45) `N ≤ C ᾱ² r² ε^{−2} log(2n/δ) (log(2 + ᾱr/ε))^C` samples, (46) total evolution time
`≤ C ᾱ r² ε^{−2} log(2n/δ) (log(2 + ᾱr/ε))^C`, at most `C (log(2 + ᾱr/ε))^C` distinct times, all in
`[0, (4ᾱk)^{−1}]`, such that for every generator `L` with a local-positive `k`-local decomposition
of weighted interaction strength at most `ᾱ` for which some threshold `τ > 0` has `r_τ ≤ r` and
`β_τ ≤ ε/(2·4^k)`, with probability at least `1 − δ` the initial estimate `χ̂` and the symmetrized
estimates `(ĥ, Ĝ)` (real `ĥ`, Hermitian `Ĝ`) satisfy `‖χ̂ − χ‖_{loc,1} ≤ ε`,
`‖(2(ĥ − h), Ĝ − G)‖_{loc,1} ≤ ε`, every independent coefficient has error at most `ε`, and both
estimates have at most `C r` nonzero entries incident on each site. The output is the thresholded
inversion `Z^{−1}` (with symmetrized `Ψ`) of estimated local coefficient sums, computed by a
straight-line real-RAM program of at most `C n^k` operations (declared unit-cost model; the cost of
processing records and fitting time polynomials is not counted). The same holds for every
coefficient-local generator (`G ⪰ 0`, every nonzero coefficient on at most `k` sites) given
`g ≥ ‖χ‖_{loc,1}`, with `ᾱ` replaced by `g` in (45)–(46) and times in `[0, (8gk)^{−1}]`. Readings:
`Õ_k` as one constant `C` with polylog argument `ᾱr/ε` (resp. `gr/ε`), `log(n/δ)` as
`log(2n/δ)`. -/
theorem theorem_4_6 (k : ℕ) (hk : 1 ≤ k) :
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
          1 - δ ≤ succProb P (genK k D) (fun o => LocAcc k ε o (chi (genK k D)) ∧
            (degChi k o.1 : ℝ) ≤ C * r ∧ (cdeg k o.2 : ℝ) ≤ C * r)) ∧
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
          1 - δ ≤ succProb P (genHG x) (fun o => LocAcc k ε o (chi (genHG x)) ∧
            (degChi k o.1 : ℝ) ≤ C * r ∧ (cdeg k o.2 : ℝ) ≤ C * r)) ∧
        ∃ (ν : ℝ) (yest : P.Record → Arr n), 0 < ν ∧ (∀ ρ, P.output ρ = thrInvert k ν (yest ρ)) ∧
          SLPComputes (fun _ : Arr n => True) (encArr k) decChiCoeff (ChiCoeffAgree k) (thrInvert k ν)
            (C * (n : ℝ) ^ k)) := by sorry

end RobustLindbladLearn
