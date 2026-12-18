-- Prove2me | Theorems.hex_de.hex_1b.Thm_NeutronDiffQ_lemma_4
-- name    : NeutronDiffQ.lemma_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:54.756855+00:00
-- url     : https://prove2.me/theorems/de1b08b3-d973-507a-99d8-18e9e4852c9d
-- title:
--   Lemma 4 — 3D Laplacian: $\lambda_{\min}=\Theta(h^3)$, $\lambda_{\max}=\Theta(h)$, $\kappa=\Theta(h^{-2})$
-- statement:
--   Let $h=1/n$ and let $P^{(3)}$ be the 3D finite element Laplacian $P^{(3)}_{\mathbf m\mathbf m'}=\int_{[0,1]^3}\nabla\varphi_{\mathbf m}\cdot\nabla\varphi_{\mathbf m'}\,dx$ (Definition 6). As $h\to0$,
--   $$\lambda_{\min}(P^{(3)})=\Theta(h^3),\qquad \lambda_{\max}(P^{(3)})=\Theta(h),\qquad \kappa(P^{(3)})=\Theta\big((1/h)^2\big).$$
--
--   This is the input to the bounds on the stiffness matrix $L$ (Theorem 2).
--
--   Differences from the source: none.
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Lemma 4, p. 12

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open scoped Matrix

namespace NeutronDiffQ

/-- **Lemma 4** (arXiv:2604.05098v2, p. 12). The minimum and maximum eigenvalues of the 3D
Laplacian `P^(3)` are `Θ(h³)` and `Θ(h)`, and its condition number is `Θ((1/h)²)`, as
`h = 1/n → 0`. -/
theorem lemma_4 :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (1 / (n : ℝ)) ^ 3 ≤ eigMin (lapMat 3 n) ∧
        eigMin (lapMat 3 n) ≤ C * (1 / (n : ℝ)) ^ 3) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (1 / (n : ℝ)) ≤ eigMax (lapMat 3 n) ∧ eigMax (lapMat 3 n) ≤ C * (1 / (n : ℝ))) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (n : ℝ) ^ 2 ≤ condNum (lapMat 3 n) ∧ condNum (lapMat 3 n) ≤ C * (n : ℝ) ^ 2) := by sorry

end NeutronDiffQ
