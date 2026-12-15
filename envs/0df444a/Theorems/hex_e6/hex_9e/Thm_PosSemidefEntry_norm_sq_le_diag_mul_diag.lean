-- Prove2me | Theorems.hex_e6.hex_9e.Thm_PosSemidefEntry_norm_sq_le_diag_mul_diag
-- name    : PosSemidefEntry.norm_sq_le_diag_mul_diag
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T05:09:29.90965+00:00
-- url     : https://prove2.me/theorems/e69e3c97-7479-5c85-991d-5bf1d751fceb
-- title:
--   Cauchy-Schwarz for the entries of a positive semidefinite matrix
-- statement:
--   **Cauchy–Schwarz for the entries of a positive semidefinite matrix.** If $M \succeq 0$ then for all
--   indices $i, j$,
--
--   $$|M_{ij}|^2 \;\le\; \operatorname{Re}(M_{ii})\cdot \operatorname{Re}(M_{jj}).$$
--
--   An off-diagonal entry is controlled by the two diagonal entries in its row and column. Equivalently,
--   the $2\times 2$ principal minor on $\{i,j\}$ has nonnegative determinant. This is the entrywise form
--   of Cauchy–Schwarz for the semi-inner product $\langle u, v\rangle_M = u^{\dagger} M v$, and it is
--   what lets one bound a sum of matrix entries by a sum of its diagonal — for a density matrix, by its
--   measurement probabilities.
--
--   **Formalization Note** The diagonal entries of a positive semidefinite complex matrix are real and
--   nonnegative, so the right-hand side is stated with `Complex.re`. No finiteness or decidability
--   assumption on the index type is needed.
-- source:
--   Derived statement, proved here. The entrywise Cauchy-Schwarz bound for positive semidefinite matrices, which Mathlib does not have; it is the step that Gottesman-Chuang, 'Quantum Digital Signatures' (arXiv:quant-ph/0105032v2), Appendix A asserts without derivation.

import Mathlib

open scoped Matrix ComplexOrder

namespace PosSemidefEntry

theorem norm_sq_le_diag_mul_diag {ι : Type*} {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i j : ι) :
    ‖M i j‖ ^ 2 ≤ (M i i).re * (M j j).re := by sorry

end PosSemidefEntry
