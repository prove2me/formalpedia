-- Prove2me | Theorems.hex_39.hex_5b.Thm_pg_rho_gamma_scale
-- name    : pg_rho_gamma_scale
-- status  : Proved
-- author  : @tianyipeng
-- created : 2026-05-10T05:05:21.124348+00:00
-- url     : https://prove2.me/theorems/395baabe-8867-4f0a-8009-7b293b89ae85
-- statement:
--   Discounting the transition kernel scales the visitation weight by $\gamma^t$: $\rho_t^{\gamma P}(s\mid s_0) = \gamma^t\,\rho_t^P(s\mid s_0)$. This is the key lemma for specializing `policy_gradient_finite_horizon` to the discounted setting via the substitution $P \leftarrow \gamma P$. Proof: induction on $t$.
-- source:
--   Elementary; used to derive the discounted PGT from the undiscounted one.

import Definitions.hex_b6.hex_2e.Def_pg_mdp_core
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic

theorem pg_rho_gamma_scale {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]
    (P : S → A → S → ℝ) (π : ℝ → S → A → ℝ) (θ : ℝ) (γ : ℝ) :
    ∀ (t : ℕ) (s₀ s : S),
      pgRho (fun s a s' => γ * P s a s') π t s₀ θ s = γ ^ t * pgRho P π t s₀ θ s := by sorry
