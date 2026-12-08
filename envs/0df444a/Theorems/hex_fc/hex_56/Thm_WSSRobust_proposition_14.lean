-- Prove2me | Theorems.hex_fc.hex_56.Thm_WSSRobust_proposition_14
-- name    : WSSRobust.proposition_14
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:40:33.757367+00:00
-- url     : https://prove2.me/theorems/fc56cae2-b6df-54e8-9e30-2b119b910452
-- title:
--   Proposition 14 (telescoping bound): $|\mathbb E^{\otimes\sigma_i}[f]-\mathbb E^{\rho^{\otimes n}}[f]|\le n\varepsilon\Delta(f)$
-- statement:
--   Let $\rho$ be a state, $\varepsilon\ge0$, and $\omega=\bigotimes_{i=1}^n\sigma_i$ a product of states with $T(\sigma_i,\rho)\le\varepsilon$ for all $i$.
--
--   - For every real function $f$ of the outcome, $|\mathbb E^\omega_{\rm meas}[f(\lambda)]-\mathbb E^{\rho^{\otimes n}}_{\rm meas}[f(\lambda)]|\le n\varepsilon\Delta(f)$ (eq. (25)).
--   - In particular, if $\Delta(f)\le1/n$ the two expectations differ by at most $\varepsilon$.
--   - This holds for $f=\lambda_k/n$ and for $f=\tfrac12\|\lambda/n-q\|_1$ (any $q\in\mathbb R^d$).
--
--   Differences from the source: none.
-- source:
--   Visnevskyi and Mančinska, arXiv:2610.03582v3, Proposition 14, p. 12

import Mathlib
import Definitions.hex_2e.hex_d7.Def_WSSRobust_Observables

noncomputable section

open scoped Matrix Topology
open Filter

namespace WSSRobust

open QAlgorithms QAlgorithms.Schur

/-- Proposition 14 (Telescoping bound), arXiv:2610.03582v3, p. 12, eq. (25). Let
`ω = ⊗_{i=1}^n σ_i` be a product state with `T(σ_i, ρ) ≤ ε` for all `i`. Then for every real
function `f` of the outcome, `|E^ω_meas[f(λ)] − E^{ρ^{⊗n}}_meas[f(λ)]| ≤ n ε ∆(f)`; in particular,
if `∆(f) ≤ 1/n` the two expectations differ by at most `ε`, which holds for `f = λ_k/n` and for
`f = ½‖λ/n − q‖₁` (any `q ∈ ℝ^d`). -/
theorem proposition_14 {d n : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : IsDensityMatrix ρ)
    (ε : ℝ) (hε : 0 ≤ ε) (σ : Fin n → Matrix (Fin d) (Fin d) ℂ)
    (hσ : ∀ i, IsDensityMatrix (σ i)) (hclose : ∀ i, traceDist (σ i) ρ ≤ ε) :
    (∀ f : Partition d n → ℝ,
      |expMeas (prodState σ) f - expMeas (piKron n ρ) f| ≤ n * ε * oneBoxVariation f) ∧
    (∀ f : Partition d n → ℝ, oneBoxVariation f ≤ 1 / (n : ℝ) →
      |expMeas (prodState σ) f - expMeas (piKron n ρ) f| ≤ ε) ∧
    (∀ k : Fin d,
      |expMeas (prodState σ) (fun lam => estimate lam k) -
        expMeas (piKron n ρ) (fun lam => estimate lam k)| ≤ ε) ∧
    (∀ q : Fin d → ℝ,
      |expMeas (prodState σ) (loss q) - expMeas (piKron n ρ) (loss q)| ≤ ε) := by sorry

end WSSRobust
