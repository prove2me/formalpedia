-- Prove2me | Theorems.hex_f5.hex_f6.Thm_AdessoEoF_corollary_S9
-- name    : AdessoEoF.corollary_S9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:00.911047+00:00
-- url     : https://prove2.me/theorems/f5f6e0d4-8e0f-5e98-b88c-4706857f48e9
-- title:
--   Corollary S9 — $S(\rho)\ge g((1-\delta)^2/(4\delta))$ with $\delta=\|[a,\sqrt\rho]\|_2^2$
-- statement:
--   For every single-mode state $\rho$ with finite mean energy, with $\delta=\delta(\rho)=\|[a,\sqrt\rho]\|_2^2$,
--
--   $$
--   S(\rho)\ge g\Big(\frac{(1-\delta)^2}{4\delta}\Big)\qquad(0<\delta<1),
--   $$
--
--   the bound being replaced by zero for $\delta\ge1$, with equality for all displaced thermal states $D(\alpha)\tau_sD(\alpha)^\dagger$.
--
--   Small quantum quadrature fluctuations (Wigner–Yanase skew information) force a large entropy.
--
--   Differences from the source:
--   - encoding: states and operators on the Fock space → coefficient functions and Fock-basis matrices; one mode has index type `Unit → ℕ` ($\cong\mathbb N$); reason: a separable Hilbert space with its Fock basis; same instances
--   - encoding: the piecewise bound → one bound function equal to $0$ outside $0<\delta<1$, evaluated at the real part of the $[0,\infty]$-valued $\delta$; reason: $\delta$ is finite for finite-energy states; the zero branch is nonnegativity of $S$
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, Corollary S9, p. 18, Eqs. (S123)-(S124)

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_83.hex_d2.Def_AdessoEoF_Skew

open scoped ENNReal

namespace AdessoEoF

/-- **Corollary S9 (entropy and Wigner–Yanase skew information).** arXiv:2608.01909v3,
Corollary S9, p. 18, Eqs. (S123)–(S124). For every single-mode state `ρ` with finite mean energy,
with `δ = δ(ρ) = ‖[a, √ρ]‖₂²`: `S(ρ) ≥ g((1 − δ)²/(4δ))` if `0 < δ < 1`, the bound being replaced
by zero for `δ ≥ 1`; and every displaced thermal state `D(α) τ_s D(α)†` (`α ∈ ℂ`, `0 ≤ s < 1`)
attains equality. -/
theorem corollary_S9 :
    (∀ ρ : Occ Unit → Occ Unit → ℂ, IsDensity ρ →
      ∑' x : Occ Unit, ENNReal.ofReal ((x () : ℝ) * (ρ x x).re) < ⊤ →
        ENNReal.ofReal (balancedBound (skewDelta ρ).toReal) ≤ vnEntropy ρ) ∧
    (∀ (α : ℂ) (s : ℝ), 0 ≤ s → s < 1 →
      vnEntropy (dispThermal α s) =
        ENNReal.ofReal (balancedBound (skewDelta (dispThermal α s)).toReal)) := by sorry

end AdessoEoF
