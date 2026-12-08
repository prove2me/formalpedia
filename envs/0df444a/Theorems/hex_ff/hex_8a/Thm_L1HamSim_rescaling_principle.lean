-- Prove2me | Theorems.hex_ff.hex_8a.Thm_L1HamSim_rescaling_principle
-- name    : L1HamSim.rescaling_principle
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:47:46.839204+00:00
-- url     : https://prove2.me/theorems/ff8a79a8-bd75-50be-be04-3194d5a21750
-- title:
--   Rescaling principle (Section 4.1, Eqs. (107)-(112)): $\|\tilde H\|_\infty=1$ and $\exp_{\mathcal T}(-i\int_0^s\tilde H)=E(t,0)$ with $s=\|H\|_{\infty,1}$
-- statement:
--   Let $t\ge0$ and let $H(\tau)$, $0\le\tau\le t$, be a Hermitian-valued time-dependent Hamiltonian that is continuous and nonzero everywhere on $[0,t]$. Let $f(\tau)=\int_0^\tau\|H(\sigma)\|_\infty d\sigma$ (107) and $s=f(t)$. Then $f$ is a strictly increasing bijection $[0,t]\to[0,s]$, and with $f^{-1}$ its inverse (any $g$ with $g(\varsigma)\in[0,t]$ and $f(g(\varsigma))=\varsigma$ for $\varsigma\in[0,s]$) and $\tilde H(\varsigma)=H(f^{-1}(\varsigma))/\|H(f^{-1}(\varsigma))\|_\infty$ (108):
--
--   - (109) $\|\tilde H(\varsigma)\|_\infty=1$ for every $\varsigma\in[0,s]$;
--   - (111) $\exp_{\mathcal T}\bigl(-i\int_0^sd\varsigma\,\tilde H(\varsigma)\bigr)=E(t,0)$;
--   - (112) $s\cdot\max_{\varsigma\in[0,s]}\|\tilde H(\varsigma)\|_\infty=s=\|H\|_{\infty,1}$ (the maximum exists).
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Mat n = Matrix (Fin n) (Fin n) ℂ; channels are functions Mat n → Mat n; reason: H ≅ ℂ^n; same operators and the same linear maps
--   - encoding: E(t,0) = expT(−i∫_0^t dτ H(τ)), the solution of the Schrödinger equation (3), with channel ℰ(t,0)(ρ) = E(t,0)ρE†(t,0) → evol H t 0 = the value at t of the continuous solution of the integral equation (5), E(τ) = I − i∫_0^τ H(σ)E(σ)dσ; evolChannel H t 0 ρ = E ρ E†; reason: the paper states that E(t,0) satisfies (5) equivalently (p. 5); for H integrable on [0,t] the solution of (5) exists and is unique, and (5) also covers the finitely many discontinuities allowed in Section 3, where no derivative exists
--   - encoding: H(τ) a time-dependent Hamiltonian defined for 0 ≤ τ ≤ t → H : ℝ → Mat n with H τ Hermitian for τ ∈ [0,t]; values outside [0,t] are never used; reason: a Hamiltonian is a Hermitian operator; every quantity of the statement depends only on H on [0,t]
--   - generalization: H continuously differentiable (standing assumption of Section 2.1, p. 5), continuous and nonzero → H continuous on [0,t] and nonzero; reason: the derivation (110) needs only f′(τ) = ‖H(τ)‖_∞ > 0, which follows from continuity and H ≠ 0; every C¹ Hamiltonian satisfies the hypothesis, so the item specializes to the printed claim
--   - reading: t unconstrained → 0 ≤ t; reason: [0,t] must be an interval; at t = 0 every claim still holds (s = 0, both evolutions are I)
--   - encoding: f⁻¹ (inverse of the clock f, Eq. (108)) → the conclusion StrictMonoOn f [0,t] ∧ f '' [0,t] = [0,s], and a universally quantified g with g(ς) ∈ [0,t] and f(g(ς)) = ς on [0,s]; reason: by the first conclusion such g exists and is unique on [0,s], so it is exactly f⁻¹ there; no junk inverse is used
--   - encoding: s · max_{ς∈[0,s]} ‖H̃(ς)‖_∞ = s = ‖H‖_{∞,1} (112) → ∃ M, IsGreatest (‖H̃‖ '' [0,s]) M ∧ s * M = s, and s = ∫ τ in 0..t, specNorm (H τ); reason: IsGreatest states that the maximum is attained and equals M
--   - encoding: ‖H‖_{∞,1} = ∫_0^t dτ ‖H(τ)‖_∞, spectral norm ‖·‖_∞ (Eqs. (10)-(11)) → ∫ τ in 0..t, specNorm (H τ), specNorm = operator norm on Euclidean ℂ^n (Mathlib L2Operator norm); reason: same quantity; the integrand is integrable under the hypotheses
-- source:
--   arXiv:1906.07115v2, Rescaling principle, Section 4.1, Eqs. (107)-(112), p. 25

import Mathlib
import Definitions.hex_89.hex_d5.Def_L1HamSim_Evolution
import Definitions.hex_f3.hex_1d.Def_L1HamSim_Rescaling

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace L1HamSim

/-- Rescaling principle for the Schrödinger equation, arXiv:1906.07115v2, Section 4.1, p. 25,
Eqs. (107)-(112). Let `t ≥ 0` and let `H(τ)`, `0 ≤ τ ≤ t`, be Hermitian, continuous and nonzero
everywhere. Let `f(τ) = ∫_0^τ ‖H(σ)‖_∞ dσ` (107) and `s = f(t)`. Then `f` is a strictly increasing
bijection `[0, t] → [0, s]`, and for its inverse `f⁻¹` (any `g` with `g(ς) ∈ [0, t]` and
`f(g(ς)) = ς` on `[0, s]`) the rescaled Hamiltonian `H̃(ς) = H(f⁻¹(ς)) / ‖H(f⁻¹(ς))‖_∞` (108)
satisfies (109) `‖H̃(ς)‖_∞ = 1` on `[0, s]`; (111) `expT(−i ∫_0^s dς H̃(ς)) = E(t, 0)`; and
(112) `s · max_{ς ∈ [0, s]} ‖H̃(ς)‖_∞ = s = ‖H‖_{∞,1}`. -/
theorem rescaling_principle {n : ℕ} (H : ℝ → Mat n) (t : ℝ) (ht : 0 ≤ t)
    (hcont : ContinuousOn H (Set.Icc 0 t))
    (hHerm : ∀ τ ∈ Set.Icc 0 t, (H τ).IsHermitian)
    (hne : ∀ τ ∈ Set.Icc 0 t, H τ ≠ 0) :
    let f : ℝ → ℝ := rescaleClock H
    let s : ℝ := f t
    (StrictMonoOn f (Set.Icc 0 t) ∧ f '' Set.Icc 0 t = Set.Icc 0 s) ∧
    ∀ g : ℝ → ℝ, (∀ ς ∈ Set.Icc 0 s, g ς ∈ Set.Icc 0 t ∧ f (g ς) = ς) →
      (∀ ς ∈ Set.Icc 0 s, specNorm (rescaledHam H g ς) = 1) ∧
      evol (rescaledHam H g) s 0 = evol H t 0 ∧
      (∃ M : ℝ, IsGreatest ((fun ς => specNorm (rescaledHam H g ς)) '' Set.Icc 0 s) M ∧
        s * M = s) ∧
      s = ∫ τ in (0 : ℝ)..t, specNorm (H τ) := by sorry

end L1HamSim
