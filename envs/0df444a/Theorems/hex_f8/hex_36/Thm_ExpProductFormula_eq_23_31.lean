-- Prove2me | Theorems.hex_f8.hex_36.Thm_ExpProductFormula_eq_23_31
-- name    : ExpProductFormula.eq_23_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:40.639051+00:00
-- url     : https://prove2.me/theorems/f836fc1d-588b-5294-b548-1c6822e831aa
-- title:
--   Eq. (23) and Eq. (31): exponential products are unitary; ‖1 − iΔtH‖ > 1 and the norm grows (corrected: ‖1 − iΔtH‖ = √(1 + Δt²‖H‖²), not ≃ 1 + Δt‖H‖)
-- statement:
--   Let $E$ be a nonzero complex Hilbert space and $A,B,H$ bounded self-adjoint operators. (a) For every real $t$ and every finite list of reals $p_1,\dots,p_M$, the product $e^{-itp_1A}e^{-itp_2B}e^{-itp_3A}\cdots$ (Eq. (23)) is unitary. (b) $\|1-i\Delta tH\|=\sqrt{1+\Delta t^2\|H\|^2}$ for every real $\Delta t$; in particular $\|1-i\Delta tH\|>1$ if $\Delta t\ne0$ and $H\ne0$ (Eq. (31)). (c) Iterating $1-i\Delta tH$ never decreases the norm of a wave function, $\|(1-i\Delta tH)^k\psi\|\le\|(1-i\Delta tH)^{k+1}\psi\|$, strictly when $\Delta t\ne0$ and $H(1-i\Delta tH)^k\psi\ne0$.
--
--   Differences from the source:
--   - correction: ‖1 − iΔtH‖ ≃ 1 + Δt‖H‖ > 1 (Eq. (31)) → ‖1 − iΔtH‖ = √(1 + Δt²‖H‖²), hence > 1 for Δt ≠ 0, H ≠ 0; reason: for self-adjoint H, (1 − iΔtH)*(1 − iΔtH) = 1 + Δt²H² and the C*-identity gives the value; counterexample to the printed first-order value: H = 1 on ℂ, ‖1 − iΔt‖ = √(1 + Δt²) = 1 + Δt²/2 + O(Δt⁴) ≠ 1 + Δt + o(Δt); the inequality > 1 that the paper uses is unchanged
--   - reading: Hermitian operators A, B, H → bounded self-adjoint operators on a nonzero complex Hilbert space; reason: Banach-algebra reading of the standing assumptions; on the zero space every operator has norm 0 and (b) would fail trivially
--   - reading: "the norm typically increases monotonically as the time passes" (p. 4) → non-decreasing for every ψ, strictly increasing whenever H(1 − iΔtH)^kψ ≠ 0; reason: "typically" read as: except when H annihilates the current state
--   - encoding: e^{−itp₁A}e^{−itp₂B}e^{−itp₃A}⋯e^{−itp_MB} → alternating product of a list of reals starting with A, of any length; reason: covers the paper's product for every M
-- source:
--   Hatano and Suzuki, Finding Exponential Product Formulas of Higher Orders, arXiv:math-ph/0506007v1, Eq. (23) and Eq. (31), p. 4

import Mathlib
import Definitions.hex_0f.hex_57.Def_ExpProductFormula_Products

set_option autoImplicit false

open NormedSpace

namespace ExpProductFormula

/-- Eq. (23) and Eq. (31) (arXiv:math-ph/0506007v1, pp. 4–5; corrected: the printed value
`‖1 − iΔtH‖ ≃ 1 + Δt‖H‖` is replaced by the exact value `√(1 + Δt²‖H‖²)`). Let `E` be a nonzero
complex Hilbert space and `A, B, H` bounded self-adjoint operators on `E`.
(a) For every real `t` and real `p₁, …, p_M`, the exponential product
`e^{−itp₁A} e^{−itp₂B} e^{−itp₃A} ⋯` (Eq. (23)) is unitary.
(b) The perturbational approximant `I − iΔtH` (Eq. (30)) has norm `√(1 + Δt²‖H‖²)`; in
particular `‖I − iΔtH‖ > 1` when `Δt ≠ 0` and `H ≠ 0` (Eq. (31)).
(c) Iterating it never decreases the norm of a wave function:
`‖(I − iΔtH)^k ψ‖ ≤ ‖(I − iΔtH)^{k+1} ψ‖` for all `ψ` and `k`, with strict inequality when
`Δt ≠ 0` and `H (I − iΔtH)^k ψ ≠ 0`. -/
theorem eq_23_31 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Nontrivial E] (A B H : E →L[ℂ] E) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hH : IsSelfAdjoint H) :
    (∀ (t : ℝ) (p : List ℝ),
      altExpProd A B (p.map fun pj => -(Complex.I * ((t * pj : ℝ) : ℂ))) ∈ unitary (E →L[ℂ] E)) ∧
    (∀ Δt : ℝ, ‖(1 : E →L[ℂ] E) - (Complex.I * (Δt : ℂ)) • H‖ = Real.sqrt (1 + Δt ^ 2 * ‖H‖ ^ 2)) ∧
    (∀ Δt : ℝ, Δt ≠ 0 → H ≠ 0 → 1 < ‖(1 : E →L[ℂ] E) - (Complex.I * (Δt : ℂ)) • H‖) ∧
    (∀ (Δt : ℝ) (ψ : E) (k : ℕ),
      ‖(((1 : E →L[ℂ] E) - (Complex.I * (Δt : ℂ)) • H) ^ k) ψ‖ ≤
        ‖(((1 : E →L[ℂ] E) - (Complex.I * (Δt : ℂ)) • H) ^ (k + 1)) ψ‖) ∧
    (∀ (Δt : ℝ) (ψ : E) (k : ℕ), Δt ≠ 0 →
      H ((((1 : E →L[ℂ] E) - (Complex.I * (Δt : ℂ)) • H) ^ k) ψ) ≠ 0 →
      ‖(((1 : E →L[ℂ] E) - (Complex.I * (Δt : ℂ)) • H) ^ k) ψ‖ <
        ‖(((1 : E →L[ℂ] E) - (Complex.I * (Δt : ℂ)) • H) ^ (k + 1)) ψ‖) := by sorry

end ExpProductFormula
