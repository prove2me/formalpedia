-- Prove2me | Theorems.hex_ea.hex_81.Thm_FullHolant_Supplement_lemma_F_6_9_group_invariance
-- name    : FullHolant.Supplement.lemma_F_6_9_group_invariance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:24:55.066473+00:00
-- url     : https://prove2.me/theorems/ea81bb32-1035-5506-ae18-81c89a9c3a8e
-- title:
--   Lemma F.6.9 (group invariance) — $\mathrm{GO}(X)$ closure and cancellation of normalizations in the original basis
-- statement:
--   Let $X = \begin{pmatrix}0&1\\1&0\end{pmatrix}$ and let $A, D$ be invertible $2\times2$ complex matrices with
--   $$A^{\mathsf T}XA = \mu X, \qquad D^{\mathsf T}XD = \nu X, \qquad \nu \ne 0,$$
--   so that $A, D \in \mathrm{GO}(X)$. Then:
--
--   1. $(DA)^{\mathsf T}X(DA) = \nu\mu\,X$, so the accumulated basis $A_{i+1} = D_iA_i$ again satisfies (F.14).
--   2. $(D^{-1})^{\mathsf T}XD^{-1} = \nu^{-1}X$, so $D^{-1} \in \mathrm{GO}(X)$.
--   3. For every transfer matrix $T$,
--   $$(DA)^{-1}\,(DTD^{-1})\,(DA) = A^{-1}\,T\,A .$$
--
--   A global normalization by $D$ conjugates every transfer class, $T \mapsto DTD^{-1}$. By item 3, this conjugation cancels when the group is expressed in the original basis through $A_{i+1} = DA_i$, so $G_{i+1} = [A_{i+1}]^{-1}G(F_{i+1})[A_{i+1}] = G_i$. Items 1–2 keep the invariant $A_i^{\mathsf T}XA_i = \mu_iX$ along the sequence.
--
--   **Formalization Note.** Matrices are `Matrix (Fin 2) (Fin 2) ℂ`, invertibility is `IsUnit det`, and `⁻¹` is the matrix inverse.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.9 (Eq. (F.14): A_iᵀ X A_i = µ_i X; 'a global normalization leaves G_i unchanged') and its proof ('A normalization conjugates the complete transfer group by [D_i], which cancels when the group is expressed in the original basis using [A_{i+1}] = [D_i A_i]'), pp.F-33–F-34 (PDF pp.51–52).

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

theorem lemma_F_6_9_group_invariance
    (A D T : Matrix (Fin 2) (Fin 2) ℂ) (μ ν : ℂ)
    (hA : A.transpose * !![0, 1; 1, 0] * A = μ • !![0, 1; 1, 0])
    (hD : D.transpose * !![0, 1; 1, 0] * D = ν • !![0, 1; 1, 0])
    (hAu : IsUnit A.det) (hDu : IsUnit D.det) (hν : ν ≠ 0) :
    (D * A).transpose * !![0, 1; 1, 0] * (D * A) = (ν * μ) • !![0, 1; 1, 0] ∧
    (D⁻¹).transpose * !![0, 1; 1, 0] * D⁻¹ = ν⁻¹ • !![0, 1; 1, 0] ∧
    (D * A)⁻¹ * (D * T * D⁻¹) * (D * A) = A⁻¹ * T * A := by sorry

end FullHolant.Supplement
