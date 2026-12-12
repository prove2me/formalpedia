-- Prove2me | Theorems.hex_db.hex_7d.Thm_SymBoolFunc_twoSidedHankel_det_ne_zero
-- name    : SymBoolFunc.twoSidedHankel_det_ne_zero
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.378563+00:00
-- url     : https://prove2.me/theorems/db7d43c5-2d5e-5341-a6e7-9559b3a169ee
-- title:
--   Lemma 3.2 (Hankel matrices of a sequence with minimal polynomial of degree $d$ are nonsingular)
-- statement:
--   Let $K$ be a field and $y=(y_k)_{k\in\mathbb Z}$ a two-sided sequence in $K$. Suppose $P\in K[z]$ is the **minimal polynomial** of $y$: $P$ is monic, $y$ satisfies $P$ (i.e. $\sum_j p_j\,y_{k+j}=0$ for every $k\in\mathbb Z$, where $P=\sum_jp_jz^j$), and $P$ divides every polynomial that $y$ satisfies. Let $d=\deg P\ge1$. Then for every $k\in\mathbb Z$ the $d\times d$ Hankel matrix is nonsingular:
--   $$\det\bigl(y_{k+i+j}\bigr)_{0\le i,j<d}\ne0 .$$
--
--   This is the first part of Lemma 3.2. It is used whenever an integer Hankel matrix of the sign word on the agreement interval must have determinant of modulus at least one: in Corollaries 5.3, 5.5 and 5.6.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 3.3, Lemma 3.2 (first assertion). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/MinimalPolynomial.lean#L197-L239

import Mathlib
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial

namespace SymBoolFunc

open Polynomial

variable {K : Type*} [Field K]

theorem twoSidedHankel_det_ne_zero {y : ℤ → K} {P : K[X]} (hP : IsMinimalPolynomial y P)
    (_hd : 1 ≤ P.natDegree) (k : ℤ) : (twoSidedHankel y k P.natDegree).det ≠ 0 := by sorry

end SymBoolFunc
