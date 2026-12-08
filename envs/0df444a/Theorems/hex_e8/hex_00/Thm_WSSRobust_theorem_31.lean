-- Prove2me | Theorems.hex_e8.hex_00.Thm_WSSRobust_theorem_31
-- name    : WSSRobust.theorem_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:20.173188+00:00
-- url     : https://prove2.me/theorems/e800d6dd-f403-5b0f-a6ba-4dd9fd449f97
-- title:
--   Theorem 31 (Wasserstein robustness of spectrum estimation): $\mathbb E^\omega[\tfrac12\|\hat p-p\|_1]\le\eta(n,d)+\tfrac1n\|\omega-\rho^{\otimes n}\|_{W_1}$ for every input $\omega$
-- statement:
--   Let $n\ge1$, $\rho$ a state on $\mathbb C^d$ with $p=\operatorname{spec}\rho$, and $\omega$ any state on $(\mathbb C^d)^{\otimes n}$, correlated or entangled.
--
--   - For every real function $f$ of the outcome, $|\mathbb E^\omega_{\rm meas}[f(\lambda)]-\mathbb E^{\rho^{\otimes n}}_{\rm meas}[f(\lambda)]|\le\Delta(f)\,\|\omega-\rho^{\otimes n}\|_{W_1}$ (eq. (41)).
--   - In particular, $\mathbb E^\omega_{\rm meas}[\tfrac12\|\hat p-p\|_1]\le\eta(n,d)+\frac1n\|\omega-\rho^{\otimes n}\|_{W_1}$ (eq. (42)).
--
--   Differences from the source:
--   - encoding: W1 distance as the minimum of eq. (34) → the infimum of the same set (w1Dist); reason: the set is nonempty for states and the minimum is attained, so the values agree
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Theorem 31, p. 16

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Theorem 31 (Wasserstein robustness of spectrum estimation), arXiv:2610.03582v3, p. 16,
eqs. (41)–(42). Let `ω` be any state on `(ℂ^d)^{⊗n}`, correlated or entangled, and `ρ` a state on
`ℂ^d` (`p = spec ρ`). Then for every real function `f` of the outcome,
`|E^ω_meas[f(λ)] − E^{ρ^{⊗n}}_meas[f(λ)]| ≤ ∆(f) ‖ω − ρ^{⊗n}‖_{W1}`, and in particular
`E^ω_meas[½‖p̂ − p‖₁] ≤ η(n, d) + (1/n) ‖ω − ρ^{⊗n}‖_{W1}`. -/
theorem theorem_31 {d n : ℕ} (hn : 1 ≤ n) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : IsDensityMatrix ρ) (ω : Op d n) (hω : IsDensityMatrix ω) :
    (∀ f : Partition d n → ℝ,
      |expMeas ω f - expMeas (piKron n ρ) f| ≤ oneBoxVariation f * w1Dist ω (piKron n ρ)) ∧
    expMeas ω (loss (spec ρ)) ≤ eta n d + w1Dist ω (piKron n ρ) / n := by sorry

end WSSRobust
