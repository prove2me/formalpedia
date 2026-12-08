-- Prove2me | Theorems.hex_f6.hex_41.Thm_HarrowThesis_QuantumTypes_eq_6_23
-- name    : HarrowThesis.QuantumTypes.eq_6_23
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:15:01.03626+00:00
-- url     : https://prove2.me/theorems/f6419663-4d0f-515e-a3e4-80de51844c51
-- title:
--   Eq. (6.23): $\operatorname{Tr}\Pi^n_{r,\delta}\rho^{\otimes n}\ge1-\exp(-n\delta^2/2)(n+d)^{d(d+1)/2}$
-- statement:
--   Let $\rho$ be a $d\times d$ density matrix with eigenvalues $r_1\ge\cdots\ge r_d$ ($r=\operatorname{spec}\rho$), $n\ge1$ and $\delta\ge0$. The typical projector $\Pi^n_{r,\delta}=\sum_{\lambda\in\mathcal I_{d,n}:\ \|\bar\lambda-r\|_1\le\delta}\Pi_\lambda$ (Eq. (6.22)) satisfies
--   $$\operatorname{Tr}\Pi^n_{r,\delta}\rho^{\otimes n}\ge1-\exp\!\Big(-\frac{n\delta^2}2\Big)(n+d)^{d(d+1)/2},$$
--   with $\exp$ base 2.
--
--   Differences from the source:
--   - encoding: n ≥ 1 implicit (t̄ = t/n, λ̄ = λ/n) → hypothesis 0 < n; reason: the normalized type/diagram is undefined at n = 0; excludes only that undefined case
--   - encoding: ρ a d × d density matrix with eigenvalues r₁ ≥ ⋯ ≥ r_d (r = spec ρ) → IsSpectrumOf ρ r: r sorted probability vector and ρ = U diag(r) U* with U unitary; reason: the spectral theorem; every density matrix has exactly one such r
--   - encoding: Tr Π^n_{r,δ} ρ^{⊗n} (a real number) → real part of the complex matrix trace; reason: the trace is real (Π_λ and ρ^{⊗n} Hermitian), so the real part is the trace
--   - reading: δ is the radius of the ball B_δ(r) = {λ̄ : ‖λ̄ − r‖₁ ≤ δ}, its range not stated at (6.23) (p. 130: 'for any δ > 0') → hypothesis 0 ≤ δ; reason: a radius is nonnegative; for δ < 0 the projector is 0 and the printed bound can fail, and δ = 0 is included since the bound holds there
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (6.23), p. 129

import Mathlib
import Definitions.hex_85.hex_71.Def_HarrowThesis_QuantumTypes_Basic

noncomputable section

open scoped Matrix

namespace HarrowThesis.QuantumTypes

open QAlgorithms KWSpectrum.Estimator

/-- Harrow, arXiv:quant-ph/0512255v1, Eq. (6.23), p. 129 (§6.2): let `ρ` be a `d × d` density
matrix with eigenvalues `r₁ ≥ ⋯ ≥ r_d` (`r = spec ρ`), `n ≥ 1` and `δ ≥ 0`. The typical
projector `Π^n_{r,δ} = Σ_{λ : ‖λ̄ − r‖₁ ≤ δ} Π_λ` (Eq. (6.22)) satisfies
`Tr Π^n_{r,δ} ρ^{⊗n} ≥ 1 − exp(−nδ²/2) (n + d)^{d(d+1)/2}`, `exp` base 2. -/
theorem eq_6_23 {d n : ℕ} (hn : 0 < n) (ρ : Matrix (Fin d) (Fin d) ℂ) (r : Fin d → ℝ)
    (hr : IsSpectrumOf ρ r) (δ : ℝ) (hδ : 0 ≤ δ) :
    1 - (2 : ℝ) ^ (-((n : ℝ) * δ ^ 2 / 2)) * (n + d : ℝ) ^ (d * (d + 1) / 2) ≤
      (typicalProjector d n r δ * piKron n ρ).trace.re := by sorry

end HarrowThesis.QuantumTypes
