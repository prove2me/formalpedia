-- Prove2me | Theorems.hex_ef.hex_ec.Thm_QLSSimOpt_proposition_5_3
-- name    : QLSSimOpt.proposition_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:31.611551+00:00
-- url     : https://prove2.me/theorems/efec8714-aa2a-5df2-9848-04140da930d9
-- title:
--   Proposition 5.3 — correction identity: I ⪯ I + κ⁻²A⁻² ⪯ 2I and (I + κ⁻²A⁻²)A(A² + κ⁻²I)⁻¹ = A⁻¹
-- statement:
--   Let $\kappa\ge1$ and let $A$ be a Hermitian matrix (any finite dimension) every eigenvalue of which lies in $[-1,-1/\kappa]\cup[1/\kappa,1]$. Then $A$ is invertible, $I\preceq I+\kappa^{-2}A^{-2}\preceq2I$ in the Loewner order, and $(I+\kappa^{-2}A^{-2})A(A^2+\kappa^{-2}I)^{-1}=A^{-1}$ (36).
--
--   Differences from the source:
--   - encoding: C^d, H_GD, finite-dimensional Hilbert spaces → vectors and matrices indexed by an arbitrary finite type (`EuclideanSpace ℂ ι`, `Matrix ι ι ℂ`); reason: every finite-dimensional space is such a space and every such type is one; same instances
--   - encoding: spec(A) ⊆ [−1, −1/κ] ∪ [1/κ, 1]; Loewner order ⪯ → every eigenvalue of the Hermitian A in that set; X ⪯ Y as Y − X positive semidefinite; reason: same statement
--   - encoding: A⁻¹ in the conclusion → IsUnit A stated as a conclusion; reason: invertibility follows from the spectral hypothesis and is implicit in the printed formula
-- source:
--   Gao, Ji, Liu, Simultaneously Query-Optimal Quantum Linear-System Algorithm, arXiv:2609.33686v1, Proposition 5.3, p. 22

import Mathlib
import Definitions.hex_34.hex_dd.Def_QLSSimOpt_Basic

set_option autoImplicit false

open QAlgorithms Matrix
open scoped ComplexConjugate

namespace QLSSimOpt

open scoped ComplexOrder

/-- Proposition 5.3 (correction identity), arXiv:2609.33686v1, p. 22. For `κ ≥ 1` and Hermitian `A`
with `spec(A) ⊆ [−1, −1/κ] ∪ [1/κ, 1]`: `A` is invertible, `I ⪯ I + κ⁻²A⁻² ⪯ 2I` (Loewner order),
and `(I + κ⁻²A⁻²) A (A² + κ⁻²I)⁻¹ = A⁻¹` (36). -/
theorem proposition_5_3 {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ℝ) (A : Matrix ι ι ℂ)
    (hκ : 1 ≤ κ) (hA : A.IsHermitian)
    (hspec : ∀ i, hA.eigenvalues i ∈ Set.Icc (-1) (-κ⁻¹) ∪ Set.Icc κ⁻¹ 1) :
    IsUnit A ∧
    ((1 + (((κ ^ 2)⁻¹ : ℝ) : ℂ) • (A⁻¹ * A⁻¹)) - 1).PosSemidef ∧
    ((2 : Matrix ι ι ℂ) - (1 + (((κ ^ 2)⁻¹ : ℝ) : ℂ) • (A⁻¹ * A⁻¹))).PosSemidef ∧
    (1 + (((κ ^ 2)⁻¹ : ℝ) : ℂ) • (A⁻¹ * A⁻¹)) * A *
        (A * A + (((κ ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ = A⁻¹ := by sorry

end QLSSimOpt
