-- Prove2me | Theorems.hex_f6.hex_1c.Thm_WellCondMPF_eq_14
-- name    : WellCondMPF.eq_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:53.840784+00:00
-- url     : https://prove2.me/theorems/f61c9c67-0ed7-59a6-a229-599cb8ebeb40
-- title:
--   Eq. (14) (one multiproduct step: $\|U_{\vec k}(\Delta)-e^{-iH\Delta}\|\le\epsilon_\Delta$)
-- statement:
--   Let $h_1,\dots,h_N$ be Hermitian operators on a finite-dimensional complex Hilbert space, $H=\sum_ih_i$, $\lambda=\sum_i\|h_i\|$. For every $m\ge1$, every order-$2m$ multiproduct formula $(\vec k,\vec a)$ and every real $\Delta$,
--
--   $$\big\|U_{\vec k}(\Delta)-e^{-iH\Delta}\big\|\le\frac{2\|\vec a\|_1|\Delta\lambda|^{2m+1}}{(2m+1)!}e^{|\Delta\lambda|}=\epsilon_\Delta.$$
--
--   Differences from the source:
--   - reading: order-2m multiproduct formula Eq. (3) → positive integer exponents k_j and real a_j solving the m rows of system (4) (IsMPF); reason: the paper reduces the order condition of Eq. (3) to system (4) on p. 2 ('all lower order error terms may be canceled by choices of coefficients a_j that solve' (4))
--   - reading: order-2m multiproduct formula, m a positive integer (the displayed system (4) always has the row Σ_j a_j = 1) → hypothesis 1 ≤ m; reason: for m = 0 the m × M system (4) has no rows and the statement fails (a = 0 gives error 1); the paper's orders are 2m ≥ 2, the base U_2 itself being order 2
--   - encoding: Hermitian matrices h_j (Hamiltonian terms) on a finite-dimensional complex Hilbert space, operator norm → self-adjoint continuous linear maps h_j : E →L[ℂ] E on a finite-dimensional complex inner product space E, with the operator norm and NormedSpace.exp; reason: same operators and norms; E of any finite dimension, N any number of terms
-- source:
--   Low, Kliuchnikov, Wiebe, Well-conditioned multiproduct Hamiltonian simulation, arXiv:1907.11679v2, Eq. (14), p. 4

import Mathlib
import Definitions.hex_18.hex_00.Def_WellCondMPF_Multiproduct
import Definitions.hex_f7.hex_be.Def_WellCondMPF_Remainder

set_option autoImplicit false

namespace WellCondMPF

/-- **Eq. (14)** (one multiproduct step; arXiv:1907.11679v2, Eq. (14), p. 4). Let `h_1, …, h_N`
be Hermitian operators on a finite-dimensional complex Hilbert space, `H = Σ_i h_i`,
`λ = Σ_i ‖h_i‖`. For every `m ≥ 1`, every order-`2m` multiproduct formula `(k, a)` (positive
integer `k_j`, system (4)) and every real `Δ`,
`‖U_k(Δ) − e^{−iHΔ}‖ ≤ 2‖a‖_1 |Δλ|^{2m+1} e^{|Δλ|} / (2m+1)! = ε_Δ`. -/
theorem eq_14 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {N : ℕ} (h : Fin N → (E →L[ℂ] E)) (hh : ∀ i, IsSelfAdjoint (h i))
    (m : ℕ) (hm : 1 ≤ m) {M : ℕ} (k : Fin M → ℕ) (a : Fin M → ℝ) (hka : IsMPF m k a)
    (Δ : ℝ) :
    ‖mpf h k a Δ - evol (hamiltonian h) Δ‖ ≤ epsStep (lam h) (condNum a) m Δ := by sorry

end WellCondMPF
