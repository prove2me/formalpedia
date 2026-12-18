-- Prove2me | Theorems.hex_fa.hex_3b.Thm_PlanckThermal_fig_S2
-- name    : PlanckThermal.fig_S2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:39.181483+00:00
-- url     : https://prove2.me/theorems/fa3b0e32-5a4b-5994-9689-d29e07c3d08f
-- title:
--   Fig. S2 caption — $p_0\le1/(1+e^{-\beta\Delta})$ and $\tilde\chi\ge\sqrt e/(1+e)$ for $\beta\Delta\le1$
-- statement:
--   Let $H=\sum_iE_i|i\rangle\langle i|$ be Hermitian with smallest eigenvalue $E_0$ and next eigenvalue $E_1$ (counted with multiplicity), spectral gap $\Delta=E_1-E_0$, let $\beta>0$ and $p_0=e^{-\beta E_0}/\sum_je^{-\beta E_j}$ the ground-state probability of $\omega(\beta,H)$. Then
--
--   $$
--   p_0\le\frac1{1+e^{-\beta\Delta}},\qquad\text{and}\qquad\beta\Delta\le1\ \Longrightarrow\ \tilde\chi\big(\omega(\beta,H)\big)\ge\frac{\sqrt e}{1+e}\approx0.44.
--   $$
--
--   Differences from the source:
--   - encoding: ground and first excited energies $E_0\le E_1$ → indices $i_0\neq i_1$ with $E_{i_0}=\min_jE_j$ and $E_{i_1}=\min_{j\neq i_0}E_j$; reason: the two smallest eigenvalues counted with multiplicity
-- source:
--   Abiuso, Rolandi, Calsamiglia, Sekatski, Perarnau-Llobet, An information-theoretic proof of the Planckian bound for thermalization, arXiv:2506.19188v1, Fig. S2 caption bounds, p. SM 8 (PDF p. 15)

import Mathlib
import Definitions.hex_fa.hex_e7.Def_PlanckThermal_Basic
import Definitions.hex_da.hex_09.Def_PlanckThermal_ChiTilde

open Matrix
open scoped ComplexOrder

namespace PlanckThermal

/-- **Fig. S2 caption bounds** (p. SM 8). Let `H = Σᵢ Eᵢ |i⟩⟨i|` be Hermitian, `E_{i₀} = E₀` its
smallest eigenvalue and `E_{i₁} = E₁` the next one (counted with multiplicity, `i₁ ≠ i₀`),
`∆ = E₁ − E₀` the spectral gap, `β > 0`, and `p₀ = e^{−βE₀}/Σⱼ e^{−βEⱼ}` the ground-state
probability of `ω(β, H)`. Then (a) `p₀ ≤ 1/(1 + e^{−β∆})`, and (b) if `β∆ ≤ 1` then
`χ̃(ω(β, H)) ≥ √e/(1 + e)`. -/
theorem fig_S2 {d : Type} [Fintype d] [DecidableEq d] (β : ℝ) (hβ : 0 < β) (H : Matrix d d ℂ)
    (U : Matrix d d ℂ) (hU : U ∈ Matrix.unitaryGroup d ℂ) (E : d → ℝ)
    (hH : H = U * Matrix.diagonal (fun i => (E i : ℂ)) * Uᴴ) (i₀ i₁ : d) (hi : i₀ ≠ i₁)
    (h0 : ∀ j, E i₀ ≤ E j) (h1 : ∀ j, j ≠ i₀ → E i₁ ≤ E j) :
    Real.exp (-β * E i₀) / (∑ j, Real.exp (-β * E j)) ≤
        1 / (1 + Real.exp (-β * (E i₁ - E i₀))) ∧
    (β * (E i₁ - E i₀) ≤ 1 →
        Real.sqrt (Real.exp 1) / (1 + Real.exp 1) ≤ chiTildeRho (gibbs β H)) := by sorry

end PlanckThermal
