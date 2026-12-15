-- Prove2me | Theorems.hex_e8.hex_35.Thm_TraceNormCompare_traceNorm_le_card_mul_frobNorm
-- name    : TraceNormCompare.traceNorm_le_card_mul_frobNorm
-- status  : Proved
-- author  : @Brian Carpenter
-- created : 2026-12-15T19:11:23.481077+00:00
-- url     : https://prove2.me/theorems/e8354749-2dc7-50fb-9bee-253cfe81389a
-- title:
--   The trace norm is at most the dimension times the Frobenius norm
-- statement:
--   The trace norm of a square complex matrix on a space of dimension $n$ is at most $n$ times its
--   Frobenius norm:
--   $$ \|M\|_1 \leq n \,\|M\|_F . $$
--   Equivalently, $\sum_i \sigma_i \leq n \max_i \sigma_i \le n \sqrt{\sum_i \sigma_i^2}$ for the
--   singular values.
-- source:
--   Derived statements, proved here. Basic comparison inequalities between the trace norm and the Frobenius norm of the QAlgorithms definitions, both expressed through the eigenvalues of M-dagger M. Submitted as the elementary bricks a trace-norm argument needs before the triangle inequality (which requires polar decomposition) is available.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances

open QAlgorithms

open scoped Matrix ComplexOrder MatrixOrder Kronecker Matrix.Norms.Frobenius

noncomputable section

namespace TraceNormCompare

theorem traceNorm_le_card_mul_frobNorm {iota : Type*} [Fintype iota] [DecidableEq iota]
    (M : Matrix iota iota ℂ) :
    traceNorm M ≤ (Fintype.card iota : ℝ) * frobNorm M := by
  sorry

end TraceNormCompare
