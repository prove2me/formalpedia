-- Prove2me | Theorems.hex_f8.hex_21.Thm_NeutronDiffQ_lemma_7
-- name    : NeutronDiffQ.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:50.691891+00:00
-- url     : https://prove2.me/theorems/f821416a-c803-5508-b22d-061c4690e247
-- title:
--   Lemma 7 — $\varepsilon_h(\lambda)=O(h^{\gamma/(2\pi)})$ for every nonzero eigenvalue
-- statement:
--   For the data of Problem 1 let $\lambda\neq0$ be an eigenvalue of Problem 2, and let
--   $$\varepsilon_h(\lambda)=\sup_{\phi\in\mathcal M(\lambda)}\inf_{\psi\in V^h_0}\|\phi-\psi\|_{H^1}$$
--   (62), the worst approximation error of a unit-norm $\lambda$-eigenfunction by the finite element space with $h=1/n$. Then
--   $$\varepsilon_h(\lambda)=O\big(h^{\gamma/(2\pi)}\big),\qquad\gamma=\sqrt{D_{\min}/D_{\max}},$$
--   with a constant depending on $\lambda$ and the data but not on $h$.
--
--   The exponent $\gamma/(2\pi)$ reflects the limited $H^{1+\gamma/(2\pi)}$ regularity of eigenfunctions with discontinuous diffusion coefficients; squaring it gives the eigenvalue rate of Theorem 6.
--
--   Differences from the source:
--   - encoding: ε_h(λ) = O(h^{γ/(2π)}) as h → 0 → ε_h(λ) ≤ C h^{γ/(2π)} for every h = 1/n, n ≥ 1, with ε_h valued in [0, ∞]; reason: equivalent: ε_h ≤ 1 always (ψ = 0 ∈ V^h_0), so a bound for small h extends to all h with a larger C
--   - reading: Problem 2: (λ, ϕ) is an eigenpair if ϕ ∈ H¹₀(Ω) and a(ϕ, ψ) = λ b(ϕ, ψ) for all ψ ∈ H¹₀(Ω) → ϕ ∈ H¹₀(Ω), ϕ not a.e. zero on Ω, and the same identity (IsWeakEigenpair); reason: with ϕ = 0 every λ would satisfy (11) and λmin would not exist; Problem 1 asks for a nonzero ϕ
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 7, p. 17

import Mathlib
import Definitions.hex_b8.hex_d4.Def_NeutronDiffQ_BabuskaOsborn

open MeasureTheory

namespace NeutronDiffQ

/-- **Lemma 7** (arXiv:2604.05098v2, p. 17). For every nonzero eigenvalue `λ` of Problem 2,
`ε_h(λ) = O(h^{γ/(2π)})` with `γ = √(Dmin/Dmax)`, `h = 1/n`; the constant depends on `λ` and the
data, not on `h`. -/
theorem lemma_7 (data : NeutronData) (lam : ℝ) (hlam : lam ∈ weakEigenvalues data)
    (hne : lam ≠ 0) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      epsH data lam n ≤ ENNReal.ofReal (C * (1 / (n : ℝ)) ^ (data.gamma / (2 * Real.pi))) := by sorry

end NeutronDiffQ
