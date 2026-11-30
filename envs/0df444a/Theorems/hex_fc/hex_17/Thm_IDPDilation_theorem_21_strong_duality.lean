-- Prove2me | Theorems.hex_fc.hex_17.Thm_IDPDilation_theorem_21_strong_duality
-- name    : IDPDilation.theorem_21_strong_duality
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:25:33.305571+00:00
-- url     : https://prove2.me/theorems/fc173277-6927-5a94-9893-1a2cc86d9dab
-- title:
--   Strong duality for the bounded LP (26): if (26) is feasible and $P\neq\emptyset$, then $g'(y)=\max_{z\in P}v(y)^\top z$ (proof of Lig26 Theorem 21)
-- statement:
--   Let $X_R\in\mathbb R^{m_R\times n_R}$, $Y_R\in\mathbb R^{k\times n_R}$, $b_R\in\mathbb R^{m_R}$, $u_R,c_R\in\mathbb R^{n_R}$ and $y\in\mathbb R^k$. Consider the linear program (26) of [Lig26],
--
--   $$g'(y)=\min\{c_R^\top x : X_Rx=b_R,\ Y_Rx=y,\ 0\le x\le u_R\},$$
--
--   and its dual $\max\{v(y)^\top z: z\in P\}$ with $v(y)=[b_R;y;u_R]$ and
--
--   $$P=\{[z_X;z_Y;z_u] : z_u\le0,\ X_R^\top z_X+Y_R^\top z_Y+z_u\le c_R\}.$$
--
--   If (26) is feasible at $y$ and $P\neq\emptyset$, then there are an optimal solution $x^*$ of (26) and an optimal dual solution $z^*\in P$ with equal objective values:
--
--   $$c_R^\top x^*=v(y)^\top z^*,\qquad c_R^\top x^*\le c_R^\top x\ \text{for all feasible }x,\qquad v(y)^\top z\le v(y)^\top z^*\ \text{for all }z\in P .$$
--
--   In particular $g'(y)=\max_{z\in P}v(y)^\top z$ is attained on both sides. This is the LP duality step in the proof of Theorem 21 of [Lig26], which identifies the finite values of $g'$ with the dual maximum used to build the surrogate objective $g$ in (27).
--
--   **Formalization Note** The three dual blocks $z_X,z_Y,z_u$ are separate vectors, inequalities are coordinatewise, and the optimality statements are given explicitly instead of via `sInf`/`sSup`.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, Appendix C, p. 39, proof of Theorem 21: 'A dual linear program of (26) is max{v(y)^⊤ z | z ∈ P} for v(y) = [b_R; y; u_R] and the polyhedron P = {[z_X; z_Y; z_u] ∈ R^{m_R} × R^k × R^{n_R}_{≤0} : X_R^⊤ z_X + Y_R^⊤ z_Y + z_u ≤ c_R}. Since (26) is either finite or infeasible, P = ∅ implies that (26) is infeasible for all y … it suffices to focus on the case where P ≠ ∅ … Duality shows that if g′(y) < ∞, then g(y) = g′(y).'

import Mathlib

namespace IDPDilation

theorem theorem_21_strong_duality {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR c : Fin nR → ℝ) (y : Fin k → ℝ)
    (hfeas : ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR)
    (hP : ∃ (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
      zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c) :
    ∃ (x : Fin nR → ℝ) (zX : Fin mR → ℝ) (zY : Fin k → ℝ) (zu : Fin nR → ℝ),
      (X.mulVec x = bR ∧ Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR) ∧
      (zu ≤ 0 ∧ X.transpose.mulVec zX + Y.transpose.mulVec zY + zu ≤ c) ∧
      c ⬝ᵥ x = bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu ∧
      (∀ x' : Fin nR → ℝ, X.mulVec x' = bR → Y.mulVec x' = y → 0 ≤ x' → x' ≤ uR →
        c ⬝ᵥ x ≤ c ⬝ᵥ x') ∧
      (∀ (zX' : Fin mR → ℝ) (zY' : Fin k → ℝ) (zu' : Fin nR → ℝ), zu' ≤ 0 →
        X.transpose.mulVec zX' + Y.transpose.mulVec zY' + zu' ≤ c →
        bR ⬝ᵥ zX' + y ⬝ᵥ zY' + uR ⬝ᵥ zu' ≤ bR ⬝ᵥ zX + y ⬝ᵥ zY + uR ⬝ᵥ zu) := by sorry

end IDPDilation
