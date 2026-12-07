-- Prove2me | Theorems.hex_e0.hex_e2.Thm_AdessoEoF_eq_10
-- name    : AdessoEoF.eq_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:18.740513+00:00
-- url     : https://prove2.me/theorems/e0e2c968-d13e-51d9-b2d0-769c306fe3a6
-- title:
--   Eq. (10) — balanced closed form $E_F(\rho)\ge g((1-\delta)^2/(4\delta))$, also for $E_C$
-- statement:
--   For every finite-energy two-mode state $\rho$, with $\delta=\mathrm{Tr}(\rho\hat D_1)$,
--
--   $$
--   E_F(\rho)\ge g\Big(\frac{(1-\delta)^2}{4\delta}\Big)\qquad(0<\delta<1),
--   $$
--
--   the right-hand side being set to zero for $\delta\ge1$; the same bound holds for the entanglement cost $E_C(\rho)$.
--
--   Differences from the source:
--   - encoding: states and operators on the Fock space → coefficient functions and Fock-basis matrices; one mode has index type `Unit → ℕ` ($\cong\mathbb N$); reason: a separable Hilbert space with its Fock basis; same instances
--   - reading: $E_F$ as the infimum over pure-state decompositions $\rho=\sum_j p_j|\psi_j\rangle\langle\psi_j|$ (Eq. (1)); Sec. S2 also mentions decompositions by probability measures → infimum over countable decompositions (indexed by $\mathbb N$, components arbitrary unit vectors), valued in $[0,\infty]$; reason: Eq. (1) is the definition the paper states; finite ensembles are padded with zero weights
--   - reading: $E_C(\rho)=\lim_m E_F(\rho^{\otimes m})/m$ → $\liminf_m E_F(\rho^{\otimes m})/m$ in lower bounds; reason: the limit is not assumed to exist; a lower bound on the liminf is the strongest form
--   - encoding: the piecewise bound ($g(\cdot)$ for $0<\delta<1$, $0$ for $\delta\ge1$) → one bound function, equal to $0$ outside $0<\delta<1$; reason: $\delta>0$ for every state; the zero branch is nonnegativity
--   - encoding: $\delta=\mathrm{Tr}(\rho\hat D_1)\in\mathbb R$ → the real part of the $[0,\infty]$-valued trace; reason: finite for finite-energy states
-- source:
--   G. Adesso, Optimality of Gaussian Entanglement of Formation, arXiv:2608.01909v3, p. 2, Eq. (10); p. 17

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars
import Definitions.hex_e7.hex_74.Def_AdessoEoF_Fock

open scoped ENNReal

namespace AdessoEoF

/-- **Balanced closed form, Eq. (10).** arXiv:2608.01909v3, p. 2 (and p. 17 for `E_C`). For every
finite-energy two-mode state `ρ`, with `δ = Tr(ρD̂_1)`:
`E_F(ρ) ≥ g((1 − δ)²/(4δ))` if `0 < δ < 1`, the right-hand side being `0` for `δ ≥ 1`; the same
bound holds for `E_C(ρ)`, here for `liminf_m E_F(ρ^{⊗m})/m`. -/
theorem eq_10 (ρ : TwoModeIdx → TwoModeIdx → ℂ) (hρ : IsDensity ρ) (hE : energyMat ρ < ⊤) :
    ENNReal.ofReal (balancedBound (eprTrace false 1 () () ρ).toReal) ≤ EF ρ ∧
      ENNReal.ofReal (balancedBound (eprTrace false 1 () () ρ).toReal) ≤ ECinf ρ := by sorry

end AdessoEoF
