-- Prove2me | Theorems.hex_f6.hex_2b.Thm_QChernoffMetric_eq_47
-- name    : QChernoffMetric.eq_47
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:56.635874+00:00
-- url     : https://prove2.me/theorems/f62bf37c-4001-530d-b18c-aea4d910f80b
-- title:
--   Eq. (47) — the quantum Chernoff metric is the Wigner–Yanase metric $\tfrac12\sum_{ij}|\langle i|d\rho|j\rangle|^2/(\sqrt{\lambda_i}+\sqrt{\lambda_j})^2$
-- statement:
--   Let $\rho$ be a full-rank $d\times d$ density matrix with eigendecomposition $\rho=\sum_i\lambda_i|i\rangle\langle i|$ ($\rho=U\,\mathrm{diag}(\lambda)\,U^\dagger$, $U$ unitary) and let $d\rho$ be Hermitian and traceless. Along $\rho-t\,d\rho$, $t\to0$, both $1-\min_{s\in[0,1]}\mathrm{tr}[\rho^s(\rho-t\,d\rho)^{1-s}]$ (Eq. (40)) and $D_{QC}(\rho,\rho-t\,d\rho)=-\log\min_s\mathrm{tr}[\rho^s(\rho-t\,d\rho)^{1-s}]$ (Eq. (27)) equal $t^2\,ds^2_{QC}+o(t^2)$ with
--   $$ds^2_{QC}=\frac12\sum_{ij}\frac{|\langle i|d\rho|j\rangle|^2}{(\sqrt{\lambda_i}+\sqrt{\lambda_j})^2}.$$
--   This is the Wigner–Yanase metric.
--
--   Differences from the source:
--   - reading: neighbouring (strictly mixed) density matrices ρ, ρ − dρ, dρ Hermitian traceless → ρ positive definite with trace 1, X Hermitian with trace 0; reason: the derivation uses (41)-(43) "for a > 0" and the series (43) for a > b, (68) needs 0 < p(b) < 1 ("strictly mixed states"); singular ρ is treated separately (pure states)
--   - encoding: ds² = D(ρ, ρ − dρ) to order dρ² ("+ higher order terms", Eqs. (39)-(40)) → Tendsto (D(ρ, ρ − t·dρ))/t² as t → 0, t ≠ 0, for each fixed direction dρ; reason: the metric is by definition the second-order coefficient along a fixed direction; same quantity
--   - encoding: min over s ∈ [0,1] → infimum ⨅ s ∈ [0,1] (Qchern, classicalQ); matrix powers by the Hermitian functional calculus with 0⁰ = 1; reason: footnote 3 says the min is properly an infimum; the infimum over [0,1] equals that over (0,1) whatever the 0⁰ convention
--   - encoding: eigenbasis {|i⟩} of ρ = Σ λ_i|i⟩⟨i| and matrix elements ⟨i|dρ|j⟩ → any eigendecomposition ρ = U diag(λ) U† with U unitary, ⟨i|dρ|j⟩ = (U† dρ U)_ij; reason: covers every choice of eigenbasis (the formula is basis independent for repeated eigenvalues)
--   - encoding: D_QC = −log Q, D_CC = −log QCC (Eqs. (27), (32)) → −Real.log of the coefficient inside the second-order limits; EReal-valued negLogE (+∞ at 0) elsewhere; reason: near t = 0 the coefficient tends to 1 > 0, so Real.log is evaluated at positive arguments; negLogE gives +∞ for orthogonal supports as the paper does
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eq. (47), p. 9

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic

open Matrix Filter Topology
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Eq. (47)** — the quantum Chernoff metric is the Wigner–Yanase metric
(arXiv:0708.2343v2, p. 9). Let `ρ` be a full-rank `d × d` density matrix with eigendecomposition
`ρ = U diag(λ) U†` (`U` unitary, so `λᵢ > 0` and `{U eᵢ}` is an eigenbasis `{|i⟩}`), and let `dρ`
be Hermitian and traceless, with matrix `⟨i|dρ|j⟩ = (U† dρ U)ᵢⱼ` in that eigenbasis. Then along
`ρ − t dρ`, `t → 0`, both `1 − min_{s∈[0,1]} tr[ρ^s (ρ − t dρ)^{1−s}]` (Eq. (40)) and
`D_QC(ρ, ρ − t dρ)` (Eq. (27)) equal
`t² · ½ Σᵢⱼ |⟨i|dρ|j⟩|² / (√λᵢ + √λⱼ)² + o(t²)`. -/
theorem eq_47 {d : ℕ} (ρ : Mat d) (hρ : ρ.PosDef) (htr : ρ.trace = 1)
    (X : Mat d) (hX : X.IsHermitian) (hX0 : X.trace = 0)
    (U : Mat d) (lam : Fin d → ℝ) (hU : IsEigendecomp ρ U lam) :
    Tendsto (fun t : ℝ => (1 - Qchern ρ (ρ - (t : ℂ) • X)) / t ^ 2) (𝓝[≠] 0)
        (𝓝 (wyForm lam (Uᴴ * X * U))) ∧
      Tendsto (fun t : ℝ => -Real.log (Qchern ρ (ρ - (t : ℂ) • X)) / t ^ 2) (𝓝[≠] 0)
        (𝓝 (wyForm lam (Uᴴ * X * U))) := by sorry

end QChernoffMetric
