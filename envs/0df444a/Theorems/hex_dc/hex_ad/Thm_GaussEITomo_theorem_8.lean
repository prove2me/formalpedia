-- Prove2me | Theorems.hex_dc.hex_ad.Thm_GaussEITomo_theorem_8
-- name    : GaussEITomo.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:57:32.369252+00:00
-- url     : https://prove2.me/theorems/dcad9784-82d3-54bb-8c73-3938e9e32c44
-- title:
--   Theorem 8 — perturbation bounds (S71) for the derivative and (S72) $\|\rho(V,t)-\rho(W,m)\|_1\le2\|V^{-1/2}(m-t)\|_2+\frac{1+\sqrt3}4\mathrm{Tr}((V^{-1}+W^{-1})|V-W|)$
-- statement:
--   1. (S71) Let $\rho(V,m)$ be an $n$-mode Gaussian state and $(X,t)$ a direction ($X$ real, $t\in\mathbb R^{2n}$) such that the Gaussian states $\rho(V+\alpha X,m+\alpha t)$ exist for $\alpha\in[0,\alpha_0)$ (resp. $(-\alpha_0,\alpha_0)$), $\alpha_0>0$. Then the trace-norm derivative at $\alpha=0$ exists (from the right, resp. two-sided) and
--   $$\Big\|\frac{d}{d\alpha}\rho(V+\alpha X,m+\alpha t)\Big|_{\alpha=0}\Big\|_1\le\frac{1+\sqrt3}{2}\mathrm{Tr}(V^{-1}|X|)+2\|V^{-1/2}t\|_2 .$$
--   2. (S72) For any two $n$-mode Gaussian states $\rho(V,t)$ and $\rho(W,m)$,
--   $$\|\rho(V,t)-\rho(W,m)\|_1\le2\|V^{-1/2}(m-t)\|_2+\frac{1+\sqrt3}{4}\mathrm{Tr}\big((V^{-1}+W^{-1})|V-W|\big).$$
--
--   Here $|A|=\sqrt{A^{\mathsf T}A}$ and the trace norm of states is the nuclear norm. Clause 2 is posed on the platform (Open) as `BosonicResources.lemma_A2` in the vacuum-$\frac12\mathbb 1$ convention; this item states the whole theorem in the paper's convention.
--
--   Differences from the source:
--   - reading: "Let $\rho(V,t)$ be a bosonic Gaussian state" with the family $\rho(V+\alpha X,m+\alpha t)$ → base point $\rho(V,m)$ and direction $(X,t)$; reason: the printed preamble reuses $t$ for the base mean and the direction; the proof (S73) differentiates at $\rho(V,m)$ along $(X,t)$
--   - reading: $\frac{d}{d\alpha}\rho(V+\alpha X,m+\alpha t)|_{\alpha=0}$ (domain unstated) → the right derivative when the family exists on $[0,\alpha_0)$, the two-sided derivative when it exists on $(-\alpha_0,\alpha_0)$; existence of the derivative is asserted; reason: the family is defined only where $V+\alpha X$ is a covariance matrix; for pure states only one-sided perturbations exist in general
--   - encoding: Gaussian states $\rho(V,m)$; $\|\cdot\|_1$ → density operators with `GaussianAt` moments (vacuum covariance $\mathbb 1$); nuclear norm `traceSize` in $[0,\infty]$; reason: the unique Gaussian state with these moments; same norm on trace-class operators
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Theorem 8, p. 21, Eqs. (S71)-(S72)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_b8.hex_de.Def_GaussEITomo_Fock

open scoped ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)

namespace GaussEITomo

/-- **Theorem 8 (perturbation bound for Gaussian states).** arXiv:2508.14979v2, Theorem 8, p. 21,
Eqs. (S71)-(S72).

(S71) Let `ρ(V, m)` be an `n`-mode Gaussian state and `(X, t)` a direction (`X` a real matrix,
`t ∈ ℝ²ⁿ`) such that the Gaussian states `ρ(V + αX, m + αt)` exist for `α ∈ [0, α₀)` (clause 1),
resp. `α ∈ (−α₀, α₀)` (clause 2), `α₀ > 0`. Then the trace-norm derivative of
`α ↦ ρ(V + αX, m + αt)` at `α = 0` exists (from the right, resp. two-sided) and
`‖d/dα ρ(V + αX, m + αt)|_{α=0}‖₁ ≤ ((1 + √3)/2) Tr(V⁻¹|X|) + 2‖V^{−1/2} t‖₂`.

(S72) For any two Gaussian states `ρ(V, t)` and `ρ(W, m)`,
`‖ρ(V, t) − ρ(W, m)‖₁ ≤ 2‖V^{−1/2}(m − t)‖₂ + ((1 + √3)/4) Tr((V⁻¹ + W⁻¹)|V − W|)`.

**Formalization Note.** The printed preamble "Let ρ(V, t) be a bosonic Gaussian state" names the
base point `ρ(V, t)` while the family is `ρ(V + αX, m + αt)`; the base point is read as `ρ(V, m)`
and `(X, t)` as the direction. The family is defined only where `V + αX` is a covariance matrix;
at the boundary of the state space (e.g. pure states) it is in general defined for `α ≥ 0` only,
hence the one-sided clause; the two-sided derivative is claimed when the family is defined on a
neighbourhood of `0`. `|A| = √(AᵀA)`; `V^{−1/2} = (√V)⁻¹`; trace norms of states are the nuclear
norm `traceSize`. -/
theorem theorem_8 (n : ℕ) :
    (∀ (V X : OscillatorCovariance (Fin n)) (m t : InterleavedQuadrature (Fin n) → ℝ)
      (α₀ : ℝ), 0 < α₀ → ∀ f : ℝ → State (Occupation (Fin n)),
      (∀ α ∈ Set.Ico 0 α₀, GaussianAt (f α).coefficients (m + α • t) (V + α • X)) →
      ∃ Δ, HasTraceNormRightDeriv (fun α => (f α).coefficients) Δ ∧
        traceSize Δ ≤ ENNReal.ofReal ((1 + Real.sqrt 3) / 2 * (V⁻¹ * matAbs X).trace +
          2 * vnorm2 ((invSqrt V).mulVec t))) ∧
    (∀ (V X : OscillatorCovariance (Fin n)) (m t : InterleavedQuadrature (Fin n) → ℝ)
      (α₀ : ℝ), 0 < α₀ → ∀ f : ℝ → State (Occupation (Fin n)),
      (∀ α ∈ Set.Ioo (-α₀) α₀, GaussianAt (f α).coefficients (m + α • t) (V + α • X)) →
      ∃ Δ, HasTraceNormDeriv (fun α => (f α).coefficients) Δ ∧
        traceSize Δ ≤ ENNReal.ofReal ((1 + Real.sqrt 3) / 2 * (V⁻¹ * matAbs X).trace +
          2 * vnorm2 ((invSqrt V).mulVec t))) ∧
    (∀ (V W : OscillatorCovariance (Fin n)) (t m : InterleavedQuadrature (Fin n) → ℝ)
      (ρ σ : State (Occupation (Fin n))),
      GaussianAt ρ.coefficients t V → GaussianAt σ.coefficients m W →
      traceSize (ρ.coefficients - σ.coefficients) ≤
        ENNReal.ofReal (2 * vnorm2 ((invSqrt V).mulVec (m - t)) +
          (1 + Real.sqrt 3) / 4 * ((V⁻¹ + W⁻¹) * matAbs (V - W)).trace)) := by sorry

end GaussEITomo
