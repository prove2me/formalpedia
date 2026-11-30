-- Prove2me | Theorems.hex_e9.hex_9a.Thm_FullHolant_Supplement_lemma_F_9_38_attachments
-- name    : FullHolant.Supplement.lemma_F_9_38_attachments
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:11:19.601711+00:00
-- url     : https://prove2.me/theorems/e99a4e7c-77e9-5206-b8d2-3e99c6b7ae4c
-- title:
--   (F.37)–(F.38) — attaching ARS binaries $B(z)$: $T_{B(z)^{\mathsf T}} = \mathrm{diag}(\bar z, z)$, and $B(z)^{\mathsf T}XB(w) \doteq X \iff w/z \in \mathbb R^\times \iff B(w) \doteq B(z)$
-- statement:
--   For $z \in \mathbb C^\times$, let $B(z) = \begin{pmatrix}0 & z\\ \bar z & 0\end{pmatrix}$ be a nonsingular ARS binary, and let $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$.
--
--   1. **(F.37), transfer.** $B(z)^{\mathsf T}X = \mathrm{diag}(\bar z, z)$.
--   2. **(F.37), normalization.** $\mathrm{diag}(\bar z, z)\,B(z) = z\bar z\, X = |z|^2 X$.
--   3. **Off-diagonal entries.** $B(z)^{\mathsf T}XB(w) = \begin{pmatrix}0 & \bar z w\\ z\bar w & 0\end{pmatrix}$.
--   4. **(F.38), first equivalence.** For $z \neq 0$, the two off-diagonal entries agree (so $B(z)^{\mathsf T}XB(w)$ is a scalar multiple of $X$) if and only if $w/z \in \mathbb R$:
--   $$\bar z w = z \bar w \iff \operatorname{Im}(w/z) = 0.$$
--   5. **(F.38), second equivalence.** For $z \neq 0$, $B(w) = \lambda B(z)$ for some $\lambda \neq 0$ if and only if $w/z \in \mathbb R^\times$.
--
--   Attaching a copy of an extracted ARS factor $B(z)$ to a mountain variable acts by the invertible diagonal map of item 1. This preserves the support and both endpoints, and item 2 normalizes that factor to $X$. Items 3–5 are the criterion that keeps previously normalized contractions in $X$-form when further factors are attached.
--
--   **Formalization Note.** Complex conjugation is `starRingEnd ℂ`. $\mathbb R^\times$-membership of $w/z$ is stated as $\operatorname{Im}(w/z) = 0$ together with $w \neq 0$.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, §F.9.1, Eqs. (F.37) ('T_{B(z)^T} = B(z)^T X = diag(z̄, z) = z̄D(z/z̄), T_{B(z)^T}B(z) = |z|^2 X') and (F.38) ('B(z)^T X B(w) ≐ X ⟺ w/z ∈ R^× ⟺ B(w) ≐ B(z). Indeed the two off-diagonal entries are z̄w and zw̄.'), p.F-60 (PDF p.78).

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

open Matrix Complex

namespace FullHolant.Supplement

theorem lemma_F_9_38_attachments :
    (∀ z : ℂ, (!![0, z; (starRingEnd ℂ) z, 0])ᵀ * !![(0 : ℂ), 1; 1, 0] =
      !![(starRingEnd ℂ) z, 0; 0, z]) ∧
    (∀ z : ℂ, !![(starRingEnd ℂ) z, 0; 0, z] * !![0, z; (starRingEnd ℂ) z, 0] =
      (z * (starRingEnd ℂ) z) • !![(0 : ℂ), 1; 1, 0]) ∧
    (∀ z w : ℂ, (!![0, z; (starRingEnd ℂ) z, 0])ᵀ * !![(0 : ℂ), 1; 1, 0] *
        !![0, w; (starRingEnd ℂ) w, 0] =
      !![0, (starRingEnd ℂ) z * w; z * (starRingEnd ℂ) w, 0]) ∧
    (∀ z w : ℂ, z ≠ 0 →
      ((starRingEnd ℂ) z * w = z * (starRingEnd ℂ) w ↔ (w / z).im = 0)) ∧
    (∀ z w : ℂ, z ≠ 0 →
      ((∃ l : ℂ, l ≠ 0 ∧ !![0, w; (starRingEnd ℂ) w, 0] = l • !![0, z; (starRingEnd ℂ) z, 0]) ↔
        (w / z).im = 0 ∧ w ≠ 0)) := by sorry

end FullHolant.Supplement
