-- Prove2me | Theorems.hex_ea.hex_c9.Thm_RamanujanLiftTower136_Tower_parallel_weight_scalar_invariance
-- name    : RamanujanLiftTower136.Tower.parallel_weight_scalar_invariance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T17:26:47.294117+00:00
-- url     : https://prove2.me/theorems/eac98ab0-6a71-55f7-b493-6b6424313409
-- title:
--   §5: scaling by $u^{-1}$ keeps the Möbius action, gives $\det=1$, and changes weight-$(2,2)$ factors by $N(u)^{-2}=1$
-- statement:
--   This records the computation in Section 5 showing that the projective level-group description of Hilbert modular forms of parallel weight $(2,2)$ agrees with the determinant-one description.
--
--   **Setting.** A level matrix $\gamma$ with totally positive unit determinant $u^2$ ($u\in\mathcal O_F^\times$) is replaced by $u^{-1}\gamma$. Under the two real embeddings $\nu\in\{+,-\}$, the entries of $\gamma$ become $a_\nu,b_\nu,c_\nu,e_\nu$ and $u$ becomes $u_\nu$, with $u_+u_-=N_{F/\mathbb Q}(u)=\pm1$.
--
--   **Statement.**
--
--   1. **Same fractional-linear action.** For $\lambda\ne0$ and $cz+e\ne0$,
--   $$\frac{\lambda az+\lambda b}{\lambda cz+\lambda e}=\frac{az+b}{cz+e}.$$
--
--   2. **Determinant one.** If $\det g=u^2$ with $u\ne0$, then $\det(u^{-1}g)=1$.
--
--   3. **Unchanged automorphy factor.** If $u_+u_-=\pm1$, then for all $X,Y$,
--   $$(u_+^{-1}X)^2\,(u_-^{-1}Y)^2=X^2Y^2 .$$
--   With $X=c_+z_++e_+$ and $Y=c_-z_-+e_-$, this is the statement that the scalar change contributes $N_{F/\mathbb Q}(u)^{-2}=1$, so the transformation law $f(\gamma_+z_+,\gamma_-z_-)=(c_+z_++e_+)^2(c_-z_-+e_-)^2f(z_+,z_-)$ is unchanged.
--
--   **Formalization Note** The embeddings are modeled by independent complex numbers; only the relation $u_+u_-=\pm1$ is used.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 5, 'The function space and the modular-form input': 'If such a matrix has determinant u^2 with u ∈ O_F^×, multiplying it by the scalar u^{-1} gives a determinant-one matrix with the same fractional-linear action and the same level condition. For parallel weight (2, 2) the scalar change contributes N_{F/Q}(u)^{-2} = 1, so the displayed transformation law is unchanged.'

import Mathlib

theorem RamanujanLiftTower136.Tower.parallel_weight_scalar_invariance :
    (∀ (l a b c e z : ℂ), l ≠ 0 → c * z + e ≠ 0 →
      (l * a * z + l * b) / (l * c * z + l * e) = (a * z + b) / (c * z + e)) ∧
    (∀ (u : ℂ) (g : Matrix (Fin 2) (Fin 2) ℂ), g.det = u ^ 2 → u ≠ 0 → (u⁻¹ • g).det = 1) ∧
    (∀ (u1 u2 X Y : ℂ), (u1 * u2 = 1 ∨ u1 * u2 = -1) →
      (u1⁻¹ * X) ^ 2 * (u2⁻¹ * Y) ^ 2 = X ^ 2 * Y ^ 2) := by sorry
