-- Prove2me | Theorems.hex_f5.hex_b5.Thm_L1HamSim_theorem_5
-- name    : L1HamSim.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:45:37.979958+00:00
-- url     : https://prove2.me/theorems/f5b5009a-edea-5d6c-8616-893bb1697d51
-- title:
--   Theorem 5 (continuous qDRIFT, short time): $\|\mathcal E(t,0)-\mathcal U(t,0)\|_\diamond\le4\|H\|_{\infty,1}^2$
-- statement:
--   Let $t>0$ and let $H(\tau)$, $0\le\tau\le t$, be a Hermitian-valued time-dependent Hamiltonian that is continuous except at finitely many points (and Bochner-integrable on $[0,t]$) and nonzero everywhere. Let $\mathcal E(t,0)(\rho)=E(t,0)\rho E(t,0)^\dagger$ with $E(t,0)=\exp_{\mathcal T}(-i\int_0^tH)$, and let $\mathcal U(t,0)$ be the continuous qDRIFT channel
--   $$\mathcal U(t,0)(\rho)=\int_0^td\tau\,p(\tau)e^{-iH(\tau)/p(\tau)}\rho\,e^{iH(\tau)/p(\tau)},\qquad p(\tau)=\|H(\tau)\|_\infty/\|H\|_{\infty,1}.$$
--   Then $\|\mathcal E(t,0)-\mathcal U(t,0)\|_\diamond\le4\|H\|_{\infty,1}^2$, where $\|H\|_{\infty,1}=\int_0^t\|H(\tau)\|_\infty d\tau$ and $\|\cdot\|_\diamond$ is the unhalved diamond norm (17).
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Mat n = Matrix (Fin n) (Fin n) ℂ; channels are functions Mat n → Mat n; reason: H ≅ ℂ^n; same operators and the same linear maps
--   - encoding: E(t,0) = expT(−i∫_0^t dτ H(τ)), the solution of the Schrödinger equation (3), with channel ℰ(t,0)(ρ) = E(t,0)ρE†(t,0) → evol H t 0 = the value at t of the continuous solution of the integral equation (5), E(τ) = I − i∫_0^τ H(σ)E(σ)dσ; evolChannel H t 0 ρ = E ρ E†; reason: the paper states that E(t,0) satisfies (5) equivalently (p. 5); for H integrable on [0,t] the solution of (5) exists and is unique, and (5) also covers the finitely many discontinuities allowed in Section 3, where no derivative exists
--   - encoding: H(τ) a time-dependent Hamiltonian defined for 0 ≤ τ ≤ t → H : ℝ → Mat n with H τ Hermitian for τ ∈ [0,t]; values outside [0,t] are never used; reason: a Hamiltonian is a Hermitian operator; every quantity of the statement depends only on H on [0,t]
--   - reading: t unconstrained ('defined for 0 ≤ τ ≤ t') → 0 < t; reason: at t = 0, ‖H‖_{∞,1} = 0, p(τ) = 0/0 is undefined, and an integral over [0,0] makes the qDRIFT channel the zero map, so the printed bound would compare the identity channel with 0; 'p(τ) is a probability density' (p. 14) presupposes a nondegenerate interval
--   - reading: continuous except at a finite number of points → PiecewiseContinuousOn H 0 t (continuous on [0,t] minus a finite set) together with IntervalIntegrable H on [0,t]; reason: a function continuous off a finite set may have a non-integrable singularity, in which case E(t,0) (Eqs. (1), (5)) and ‖H‖_{∞,1} are undefined; the added integrability excludes exactly those cases; for such H it is equivalent to integrability of ‖H(·)‖_∞, and every bounded piecewise-continuous H satisfies it (Section 6, p. 32: continuous qDRIFT needs only Lebesgue integrability)
--   - encoding: ‖H‖_{∞,1} = ∫_0^t dτ ‖H(τ)‖_∞, spectral norm ‖·‖_∞ (Eqs. (10)-(11)) → ∫ τ in 0..t, specNorm (H τ), specNorm = operator norm on Euclidean ℂ^n (Mathlib L2Operator norm); reason: same quantity; the integrand is integrable under the hypotheses
--   - encoding: ‖ℰ‖_⋄ = max{‖(ℰ ⊗ 1_H)(B)‖₁ : ‖B‖₁ ≤ 1}, B on H ⊗ H (Eq. (17)) → published RandomDimReduction.Channel.diamond of the difference map: reference of the input dimension on the left, unhalved trace norm, value in [0,∞]; the bound is compared through ENNReal.ofReal; reason: swapping the tensor factors is a unitary conjugation of B and of the output and preserves trace norms; the supremum is finite and attained for linear maps; the right-hand side is nonnegative
-- source:
--   arXiv:1906.07115v2, Theorem 5, p. 15

import Mathlib
import Definitions.hex_89.hex_d5.Def_L1HamSim_Evolution
import Definitions.hex_60.hex_ce.Def_L1HamSim_Channels
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace L1HamSim

open MeasureTheory

/-- Theorem 5 (L1-norm error bound for continuous qDRIFT, short-time version),
arXiv:1906.07115v2, p. 15, Eq. (50). Let `t > 0` and let `H(τ)`, `0 ≤ τ ≤ t`, be Hermitian,
nonzero everywhere, continuous except at finitely many points (and Bochner-integrable on
`[0, t]`). With `ℰ(t, 0)(ρ) = E(t, 0) ρ E(t, 0)†` and the continuous qDRIFT channel `U(t, 0)` of
Eq. (49) (`p(τ) = ‖H(τ)‖_∞ / ‖H‖_{∞,1}`),
`‖ℰ(t, 0) − U(t, 0)‖_⋄ ≤ 4 ‖H‖_{∞,1}²`, where `‖H‖_{∞,1} = ∫_0^t ‖H(τ)‖_∞ dτ` and `‖·‖_⋄` is the
unhalved diamond norm (17). -/
theorem theorem_5 {n : ℕ} (H : ℝ → Mat n) (t : ℝ) (ht : 0 < t)
    (hHerm : ∀ τ ∈ Set.Icc 0 t, (H τ).IsHermitian)
    (hne : ∀ τ ∈ Set.Icc 0 t, H τ ≠ 0)
    (hpc : PiecewiseContinuousOn H 0 t)
    (hint : IntervalIntegrable H volume 0 t) :
    RandomDimReduction.Channel.diamond
        (fun ρ => evolChannel H t 0 ρ - qdriftChannel H t 0 ρ) ≤
      ENNReal.ofReal (4 * (∫ τ in (0 : ℝ)..t, specNorm (H τ)) ^ 2) := by sorry

end L1HamSim
