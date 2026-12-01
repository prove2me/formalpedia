-- Prove2me | Theorems.hex_de.hex_22.Thm_BvH16_opNorm_pow_le_trace_pow
-- name    : BvH16.opNorm_pow_le_trace_pow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:58:59.310161+00:00
-- url     : https://prove2.me/theorems/de22b549-6780-58bb-9be2-bc9333167267
-- title:
--   $\|A\|^{2p}\le\operatorname{Tr}A^{2p}\le n\|A\|^{2p}$ for a real symmetric $n\times n$ matrix
-- statement:
--   Let $A$ be a real symmetric $n\times n$ matrix and write $\|A\|$ for its spectral (operator $\ell_2\to\ell_2$) norm. For every integer $p\ge 1$,
--
--   $$
--   \|A\|^{2p}\;\le\;\operatorname{Tr}\big[A^{2p}\big]\;\le\;n\,\|A\|^{2p}.
--   $$
--
--   These two elementary comparisons between the operator norm and the even trace moments are the bridge used in the moment method of Bandeira and van Handel: the left inequality gives $\mathbb E\|X\|^{2p}\le\mathbb E\operatorname{Tr}[X^{2p}]$, and the right inequality is the estimate $\operatorname{Tr}[Y_r^{2p}]\le r\|Y_r\|^{2p}$ used in the proof of their Theorem 1.1.
--
--   **Formalization Note** The norm is `HighDimProb.RandomMatrices.matrixOpNorm`, the operator norm of $A$ acting on Euclidean space; symmetry is `Matrix.IsSymm`.
-- source:
--   A. S. Bandeira and R. van Handel, Sharp nonasymptotic bounds on the norm of random matrices with independent entries, Ann. Probab. 44(4) (2016) 2479-2506, https://arxiv.org/abs/1408.6185, proof of Theorem 1.1, p. 7 (the steps E||X|| <= E[Tr X^{2p}]^{1/2p} and Tr[Y_r^{2p}] <= r||Y_r||^{2p})

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm

open scoped Matrix
open HighDimProb.RandomMatrices

namespace BvH16

theorem opNorm_pow_le_trace_pow (n p : ℕ) (hp : 1 ≤ p) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) :
    matrixOpNorm A ^ (2 * p) ≤ (A ^ (2 * p)).trace ∧
      (A ^ (2 * p)).trace ≤ n * matrixOpNorm A ^ (2 * p) := by sorry

end BvH16
