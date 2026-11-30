-- Prove2me | Theorems.hex_f2.hex_0d.Thm_FullFormalization_H_sub_H_pred_prime
-- name    : FullFormalization.H_sub_H_pred_prime
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-09T05:45:14.738666+00:00
-- url     : https://prove2.me/theorems/f20d3185-b367-4a0f-bde2-f46240caf034
-- title:
--   Telescoping identity (5.1) in the source's index form
-- statement:
--   For every $N$ and every $j \ge 1$,
--
--   $$H_N(j) - H_N(j-1) = h_N(j),$$
--
--   which is (5.1) verbatim as the source states it. Here $H_N(j) = \frac{(j+1)(j+4)}{4} - \frac{j(j+1)(j+2)(j+3)}{8(N+1)(N+2)}$ are the prefix sums (4.4) and $h_j = \frac{j+2}{2} - \frac{j(j+1)(j+2)}{2(N+1)(N+2)}$ is the weight sequence (4.3). The hypothesis $j \ge 1$ is what makes the index $j-1$ meaningful in $\mathbb{N}$.
-- source:
--   《有理动量 Nesterov 紧界与半径归一化五算法共同最坏情形 — 可审计完整证明稿》 (manuscript, 2026-10-08), §5, eq. (5.1); Lean: FullFormalization.CoefficientIdentities lines 57-61

-- Generated from F:/20261008/FullFormalization\FullFormalization\CoefficientIdentities.lean (Phase 3): skeleton subtraction, proof cut at
-- valStart (Stage 2), docstring stripped, declaration hoisted to top
-- level with its fully dotted name; body is `:= by sorry`.
/-
  FullFormalization.CoefficientIdentities

  Source: section 5, Lemma 5.1, of
  `auditable_full_proof_nag_and_five_algorithm_cn.md`.

    (5.1)  H_j - H_{j-1} = h_j
    (5.2)  H_{N-1} = d_N
    (5.3)  h_j = 1 + m_j h_{j+1}            (source index range j < N-1)
    (5.4)  h_{N-1} = 1 + m_{N-1}
    (5.5)  D_j - D_{j+1} = (j+3)/4          (j >= 1)
    (5.6)  D_{j+2} = D_{j+1} - 1 - m_j (D_j - D_{j+1})     (j >= 1)

  Every one of these is a *symbolic* identity in `N` and the running index.
  There is no finite enumeration and no numerical substitution anywhere: the
  index appears as a universally quantified natural number and the proofs are
  rational-function identities closed by `field_simp`/`ring`.

  Index convention.  Statements that in the source use `j - 1` are phrased
  here in a positive-index form (with `j = k + 1`) so that the Lean statement
  carries no truncated natural-number subtraction; the literal `j - 1` form is
  recorded as a corollary in each case, so that the transcription to the source
  stays checkable.

  Lemma 5.1 in the source states (5.3) only for `j < N-1`, but the underlying
  rational-function identity is unconditional; the source's `j = N-1` instance
  is (5.4).  The unconditional form is recorded, and the source's restricted
  form follows by specialisation.  This strengthens an *intermediate* lemma
  only; no source theorem statement is altered.

  Also recorded here are the two `a`-side relations that the telescoping
  certificate uses, (10.6) and its companion, which follow from (5.1) by
  clearing the denominators `D_j, D_{j+1}, D_{j+2}`.
-/

import Mathlib
import Definitions.hex_ed.hex_bf.Def_Coefficients
import Theorems.hex_97.hex_68.Thm_FullFormalization_H_sub_H_pred

open scoped Gradient RealInnerProductSpace

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

namespace FullFormalization

/-! ### (5.1)  `H_j - H_{j-1} = h_j` -/





/-! ### (5.2)  `H_{N-1} = d_N` -/





/-! ### (5.3)  `h_j = 1 + m_j h_{j+1}` -/



/-! ### (5.4)  `h_{N-1} = 1 + m_{N-1}` -/







/-! ### (5.5)  `D_j - D_{j+1} = (j+3)/4` -/





/-! ### (5.6)  `D_{j+2} = D_{j+1} - 1 - m_j (D_j - D_{j+1})` -/



/-! ### The `a`-side relations of the telescoping certificate

Source (10.6): `a_{j-1} D_j = a_j D_{j+1} - h_j`; companion (used at (10.9)):
`a_{j+1} D_{j+2} = a_j D_{j+1} + h_{j+1}`. -/













end FullFormalization

open FullFormalization

open scoped Gradient RealInnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxHeartbeats 2000000

theorem FullFormalization.H_sub_H_pred_prime (N j : ℕ) (hj : 1 ≤ j) : H N j - H N (j - 1) = h N j := by sorry
