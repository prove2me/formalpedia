-- Prove2me | Theorems.hex_f5.hex_22.Thm_NeutronDiffQ_theorem_3
-- name    : NeutronDiffQ.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:05.40197+00:00
-- url     : https://prove2.me/theorems/f5224d44-7df0-5335-aa72-4bf352fc0469
-- title:
--   Theorem 3 — absorption matrix $A$: both extreme eigenvalues $\Theta(h^3)$, $\kappa=\Theta(1)$
-- statement:
--   For the data of Problem 1 and $h=1/n$, the absorption matrix $A_{\mathbf m\mathbf m'}=\int_\Omega\Sigma_a\varphi_{\mathbf m}\varphi_{\mathbf m'}$ of Problem 4 satisfies, as $h\to0$,
--   $$\lambda_{\min}(A)=\Theta(h^3),\qquad\lambda_{\max}(A)=\Theta(h^3),\qquad\kappa(A)=\Theta(1),$$
--   with constants depending only on the data (through $\Sigma_{a,\min},\Sigma_{a,\max}$).
--
--   This is used to show that $I+L^{-1}A$ is well conditioned.
--
--   Differences from the source: none.
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Theorem 3, p. 13

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open scoped Matrix

namespace NeutronDiffQ

/-- **Theorem 3** (arXiv:2604.05098v2, p. 13). The minimum and maximum eigenvalues of the
absorption matrix `A` of Problem 4 are both `Θ(h³)`, and its condition number is `Θ(1)`, as
`h = 1/n → 0`; the constants depend only on the coefficient data. -/
theorem theorem_3 (data : NeutronData) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (1 / (n : ℝ)) ^ 3 ≤ eigMin (absorbMat data n) ∧
        eigMin (absorbMat data n) ≤ C * (1 / (n : ℝ)) ^ 3) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c * (1 / (n : ℝ)) ^ 3 ≤ eigMax (absorbMat data n) ∧
        eigMax (absorbMat data n) ≤ C * (1 / (n : ℝ)) ^ 3) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      c ≤ condNum (absorbMat data n) ∧ condNum (absorbMat data n) ≤ C) := by sorry

end NeutronDiffQ
