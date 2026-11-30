-- Prove2me | Theorems.hex_f9.hex_ab.Thm_FullHolant_Supplement_lemma_F_6_20_minor_vanishing
-- name    : FullHolant.Supplement.lemma_F_6_20_minor_vanishing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:13:19.114547+00:00
-- url     : https://prove2.me/theorems/f9ab4a5a-3d62-5c6b-971a-0887821078a0
-- title:
--   Lemma F.6.20 (step) — a $2\times2$ minor along a pencil $A-sB$ is quadratic in $s$, so three rank-one points make it vanish identically
-- statement:
--   Let $A, B$ be complex $2 \times 2$ matrices, for instance a $2 \times 2$ submatrix of the flattenings of two tensors spanning a line $s \mapsto A - sB$. Then:
--
--   1. **Degree at most two.** There are $\alpha, \beta, \gamma \in \mathbb C$ with
--   $$\det(A - sB) = \alpha + \beta s + \gamma s^2 \qquad (s \in \mathbb C).$$
--   2. **Vanishing.** If $s_1, s_2, s_3$ are pairwise distinct and $\det(A - s_i B) = 0$ for $i = 1,2,3$, then
--   $$\det(A - sB) = 0 \qquad \text{for every } s \in \mathbb C .$$
--
--   In Lemma F.6.20 and Proposition F.6.21, three distinct members of a pencil of binary matching products are rank one in every flattening, so every $2 \times 2$ minor vanishes at three phases. By this lemma the minors vanish along the whole pencil, so every member is rank one, which leads to the one-factor Segre ruling.
--
--   **Formalization Note.** Matrices are `Matrix (Fin 2) (Fin 2) ℂ`, and the $2 \times 2$ minor is `Matrix.det`. The coefficients $\alpha,\beta,\gamma$ are explicit polynomials in the entries of $A$ and $B$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, proof of Lemma F.6.20 ('If two supports coincide ... On their common block coordinates, every 2 × 2 minor of a matrix flattening has degree at most two along the line. Three rank-one points make these minors vanish identically'), p.F-44 (PDF p.62); used again in the proof of Proposition F.6.21 ('In its common-support case, the 2 × 2 flattening minors vanish identically').

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

namespace FullHolant.Supplement

theorem lemma_F_6_20_minor_vanishing (A B : Matrix (Fin 2) (Fin 2) ℂ) (s₁ s₂ s₃ : ℂ)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃)
    (h₁ : (A - s₁ • B).det = 0) (h₂ : (A - s₂ • B).det = 0) (h₃ : (A - s₃ • B).det = 0) :
    (∃ α β γ : ℂ, ∀ s : ℂ, (A - s • B).det = α + β * s + γ * s ^ 2) ∧
    ∀ s : ℂ, (A - s • B).det = 0 := by sorry

end FullHolant.Supplement
