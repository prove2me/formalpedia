-- Prove2me | Theorems.hex_ec.hex_73.Thm_FoundationsML_ModelSelection_balanced_subgradients_pos_imp_eta_gt_half
-- name    : FoundationsML.ModelSelection.balanced_subgradients_pos_imp_eta_gt_half
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:32:14.230053+00:00
-- url     : https://prove2.me/theorems/ec734b22-1994-5959-9804-10e24bb96afe
-- title:
--   $u>0$, $\eta v_1=(1-\eta)v_2$ with $v_1\in\partial\Phi(-u),v_2\in\partial\Phi(u)$ $\Rightarrow$ $\eta>\tfrac12$ (Prop. 4.6)
-- statement:
--   A positive point with balanced subgradients forces $\eta>\frac12$ (the sign argument in the proof of Proposition 4.6).
--
--   Let $\Phi:\mathbb R\to\mathbb R$ be convex and differentiable at $0$ with $\Phi'(0)>0$, and let $\eta\in[0,1]$ with $\eta\ne\frac12$. Let $u>0$, let $v_1$ be a subgradient of $\Phi$ at $-u$ and $v_2$ a subgradient of $\Phi$ at $u$, and assume the balance condition (4.11)
--   $$\eta\,v_1=(1-\eta)\,v_2.$$
--   Then
--   $$\eta>\tfrac12,\qquad\text{i.e.}\qquad h^*(x)=\eta-\tfrac12>0.$$
--
--   This is the book's argument for "$u^*>0\Rightarrow h^*(x)>0$" in Proposition 4.6. Since $-u<u$, monotonicity of subgradients gives $v_1\le v_2$. Since $\Phi'(0)$ is a subgradient at $0<u$, it gives $\Phi'(0)\le v_2$, so $v_2>0$. The balance condition is then incompatible with $\eta<\frac12$. Combined with the characterization of minimizers by (4.11) (`balanced_subgradients_of_phi_loss_minimizer`), it shows that a positive $\Phi$-Bayes solution forces $h^*(x)>0$.
--
--   The hypothesis $\eta\ne\frac12$ (the book's standing assumption $\eta(x)\notin\{0,1,\frac12\}$ at this point of the proof) is necessary. For $\Phi(w)=1+w$ and $\eta=\frac12$, every $u>0$ satisfies the hypotheses with $v_1=v_2=1$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, proof of Proposition 4.6, p. 76 ('Now, if u* > 0, then we have -u* < u* ... implies eta(x) > 1 - eta(x), that is h*(x) > 0')

import Mathlib

namespace FoundationsML.ModelSelection

/-- The sign argument in the proof of Proposition 4.6 (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, p. 76): for convex `Φ` with `Φ'(0) > 0`,
`η ∈ [0,1] \ {1/2}`, `u > 0`, `v₁ ∈ ∂Φ(−u)`, `v₂ ∈ ∂Φ(u)` and the balance condition (4.11)
`η v₁ = (1 − η) v₂`, one has `η > 1/2`, i.e. `h*(x) > 0`. -/
theorem balanced_subgradients_pos_imp_eta_gt_half (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ) (d : ℝ) (hd : HasDerivAt Φ d 0)
    (hd0 : 0 < d) (η u v₁ v₂ : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) (hηh : η ≠ 1 / 2) (hu : 0 < u)
    (hv₁ : ∀ w, Φ (-u) + v₁ * (w - (-u)) ≤ Φ w) (hv₂ : ∀ w, Φ u + v₂ * (w - u) ≤ Φ w)
    (hbal : η * v₁ = (1 - η) * v₂) :
    1 / 2 < η := by sorry

end FoundationsML.ModelSelection
