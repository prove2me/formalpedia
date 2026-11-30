-- Prove2me | Theorems.hex_f6.hex_72.Thm_TeschlODE_LocalBehavior_HG_global_flow_of_lipschitz
-- name    : TeschlODE.LocalBehavior.HG.global_flow_of_lipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T09:20:40.936849+00:00
-- url     : https://prove2.me/theorems/f672dce8-a44d-5000-9cd0-4cbe2242f7b0
-- title:
--   A globally Lipschitz vector field on $\mathbb{R}^n$ has a global flow
-- statement:
--   Let $F:\mathbb{R}^n\to\mathbb{R}^n$ be globally Lipschitz continuous: $|F(x)-F(y)| \le K|x-y|$ for all $x,y$ and some constant $K \ge 0$. Then the autonomous equation $\dot x = F(x)$ has a global flow: there is a map $\psi:\mathbb{R}\times\mathbb{R}^n\to\mathbb{R}^n$ with
--
--   $$
--   \psi(0,x) = x, \qquad \frac{\partial}{\partial t}\psi(t,x) = F\big(\psi(t,x)\big) \quad \text{for all } t\in\mathbb{R},\ x\in\mathbb{R}^n .
--   $$
--
--   In other words every solution of $\dot x = F(x)$ exists for all positive and negative times. This is the situation of Teschl's Theorem 2.17, since a globally Lipschitz field satisfies the linear growth bound $|F(x)| \le |F(0)| + K|x|$. In the proof of the Hartman–Grobman theorem it is applied to the globally modified vector field $Ax + g(x)$ obtained by cutting off the nonlinearity.
--
--   **Formalization Note** $\mathbb{R}^n$ is `Fin n → ℝ` with its sup norm; the Lipschitz constant is a nonnegative real `K : NNReal`.
-- source:
--   Teschl, Ordinary Differential Equations and Dynamical Systems (author's preliminary version of AMS GSM 140, 2012), p. 53, Theorem 2.17 (global existence under the linear growth bound (2.66)) combined with Theorem 2.2 (Picard–Lindelöf); used in the proof of Theorem 9.9, p. 264, for the globally modified vector field $A + g$

import Mathlib

namespace TeschlODE.LocalBehavior.HG

theorem global_flow_of_lipschitz {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) (K : NNReal)
    (hF : LipschitzWith K F) :
    ∃ ψ : ℝ → (Fin n → ℝ) → (Fin n → ℝ), (∀ x, ψ 0 x = x) ∧
      ∀ x t, HasDerivAt (fun s => ψ s x) (F (ψ t x)) t := by sorry

end TeschlODE.LocalBehavior.HG
