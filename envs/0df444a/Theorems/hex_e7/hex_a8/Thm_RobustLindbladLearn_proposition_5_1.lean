-- Prove2me | Theorems.hex_e7.hex_a8.Thm_RobustLindbladLearn_proposition_5_1
-- name    : RobustLindbladLearn.proposition_5_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:33.713226+00:00
-- url     : https://prove2.me/theorems/e7a84e58-6e8d-5540-a09e-78dd8c48d1c7
-- title:
--   Proposition 5.1 — local 1-norm physical projection: additive-ξ SDP solution is valid with error ≤ 2ε+ξ; Õ_k(n^{9k/2}log(1/ξ)) arithmetic
-- statement:
--   Proposition 5.1 (Local coefficient 1-norm physical projection), arXiv:2606.23652v2, p. 35. (fit) For every generator L with a local-positive k-local decomposition of weighted strength at most ᾱ and every estimate x̂ = (ĥ, Ĝ) with ‖(2(ĥ − h), Ĝ − G)‖_{loc,1} ≤ ε, the program (47) attains its optimum, and every additive-ξ solution (h̃, X) defines a valid k-local Lindblad generator L_{h̃, A(X)} with x^phys = (h̃, A(X)) satisfying (48) ‖(2(h^phys − h), G^phys − G)‖_{loc,1} ≤ 2ε + ξ. (cost) Fix k. There is C such that for n ≥ 1, 0 < ξ < 1 and ᾱ with ᾱ, ᾱ^{−1} ≤ n^C, an additive-ξ solution is computed from every x̂ with ‖x̂‖_{loc,1} ≤ n^C by a straight-line real-RAM program of at most C n^{9k/2} log(2/ξ) (log(2 + n/ξ))^C operations (the normalized polynomial-input convention of p. 62; declared unit-cost model).
--
--   Differences from the source:
--   - encoding: Pauli strings in {I,X,Y,Z}^{⊗n} on (C²)^{⊗n}, superoperators on M_{2^n} → the published labels Pauli n = Fin n → Fin 4 (0 = I, 1 = X, 2 = Y, 3 = Z) on the basis Fin n → Bool, superoperators as published Super matrices; a Pauli string on a region R is the n-qubit string supported in R; reason: same objects; every statement is invariant under this representation
--   - encoding: a generator admitting a local-positive k-local decomposition (5) of weighted interaction strength ≤ ᾱ → genK k D for a decomposition D (real Hamiltonian coefficients and jump coefficients on P°_e for every region |e| ≤ k) with alphaD k D ≤ ᾱ; reason: every local traceless Hermitian Hamiltonian and traceless jump operator on e has such coefficients; same instances
--   - encoding: (47): min over h̃ ∈ R^{P°_{≤k}}, X^e ⪰ 0, Σ_{e∋j} Tr X^e ≤ r_k ᾱ → SDPPoint (h̃ real on P°_{≤k}, blocks X^e on P°_e), Feasible, sdpObj, sdpOpt, IsAddSol; reason: same program
--   - encoding: "defines a valid k-local Lindblad generator" → IsValidK k of L_{h̃, A(X)} (jump operators from the spectral decompositions of the blocks); reason: p. 62
--   - reading: Õ_k(n^{9k/2} log(1/ξ)) arithmetic operations under the normalized polynomial-input convention → a straight-line unit-cost real-RAM program of length ≤ C n^{9k/2} log(2/ξ)(log(2 + n/ξ))^C returning an additive-ξ solution for every x̂ with ‖x̂‖_{loc,1} ≤ n^C, when ᾱ, ᾱ^{−1} ≤ n^C and 0 < ξ < 1; reason: the convention of p. 62 (ᾱ, ᾱ^{−1}, ‖x̂‖_{loc,1} ≤ n^{O_k(1)}, unit-cost real arithmetic); S7
--   - encoding: "(47) has an optimum" → ∃ feasible point with objective equal to sdpOpt; reason: the proof uses an optimum; stated as attainment
-- source:
--   Möbus, Bergamaschi, Stilck França, Rouzé, Robust Structure Learning of k-local Lindbladians, arXiv:2606.23652v2, Proposition 5.1, p. 35

import Mathlib
import Definitions.hex_25.hex_d5.Def_RobustLindbladLearn_Cost

set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Classical

namespace RobustLindbladLearn

open LindbladTolerant.Testing

/-- Proposition 5.1 (Local coefficient 1-norm physical projection), arXiv:2606.23652v2, p. 35.
(fit) For every generator `L` with a local-positive `k`-local decomposition of weighted strength at
most `ᾱ` and every estimate `x̂ = (ĥ, Ĝ)` with `‖(2(ĥ − h), Ĝ − G)‖_{loc,1} ≤ ε`, the program (47)
attains its optimum, and every additive-`ξ` solution `(h̃, X)` defines a valid `k`-local Lindblad
generator `L_{h̃, A(X)}` with `x^phys = (h̃, A(X))` satisfying (48)
`‖(2(h^phys − h), G^phys − G)‖_{loc,1} ≤ 2ε + ξ`.
(cost) Fix `k`. There is `C` such that for `n ≥ 1`, `0 < ξ < 1` and `ᾱ` with `ᾱ, ᾱ^{−1} ≤ n^C`, an
additive-`ξ` solution is computed from every `x̂` with `‖x̂‖_{loc,1} ≤ n^C` by a straight-line
real-RAM program of at most `C n^{9k/2} log(2/ξ) (log(2 + n/ξ))^C` operations (the normalized
polynomial-input convention of p. 62; declared unit-cost model). -/
theorem proposition_5_1 (k : ℕ) (hk : 1 ≤ k) :
    (∀ (n : ℕ) (abar ε ξ : ℝ), 0 ≤ ξ → ∀ D : Decomp n, alphaD k D ≤ abar →
      ∀ xh : CoeffArray n, locNorm k (dblH (xh - coeffs (genK k D))) ≤ ε →
        (∃ pt : SDPPoint n, pt.Feasible k abar ∧ sdpObj k xh pt = sdpOpt k abar xh) ∧
        ∀ pt : SDPPoint n, IsAddSol k abar ξ xh pt →
          IsValidK k (pt.gen k) ∧
          locNorm k (dblH (pt.coeffs k - coeffs (genK k D))) ≤ 2 * ε + ξ) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ abar ξ : ℝ, 0 < abar → abar ≤ (n : ℝ) ^ C →
      abar⁻¹ ≤ (n : ℝ) ^ C → 0 < ξ → ξ < 1 →
      SLPComputes (fun xh : CoeffArray n => locNorm k xh ≤ (n : ℝ) ^ C) (encCoeff k) decPoint
        (fun pt xh => IsAddSol k abar ξ xh pt) id
        (C * (n : ℝ) ^ ((9 * k : ℝ) / 2) * Real.log (2 / ξ) * (Real.log (2 + n / ξ)) ^ C) := by sorry

end RobustLindbladLearn
