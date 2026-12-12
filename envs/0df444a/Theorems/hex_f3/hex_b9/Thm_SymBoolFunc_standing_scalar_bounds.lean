-- Prove2me | Theorems.hex_f3.hex_b9.Thm_SymBoolFunc_standing_scalar_bounds
-- name    : SymBoolFunc.standing_scalar_bounds
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:22.057477+00:00
-- url     : https://prove2.me/theorems/f3b92bc6-9f0e-5185-b69e-8d906c2611ee
-- title:
--   Proposition 5.8(a),(b): scalar standing bounds (explicit hypotheses)
-- statement:
--   Work under the standing data of Section 4.1 ($\ell=\log(n+3)$, scales $r,M,R,\Lambda$), let $(y,P)$ be central data as in Theorem 4.1 with $d=\deg P$, and let $t$ be a working block with $u=n-2t$. Let $c_1=e^{-3/2}/32$, $C_d=4(10+224e^3)$, $u_0=c_1M^2R$, and
--   $$J=2C_dM^2\ell,\qquad C_T=4C_d\,(\log C_d+3),$$
--   and let $T$ be the total drift of $P$. Assume
--   $$M\ge2,\qquad M^3R\le n,\qquad\Lambda\ge1,\qquad 8C_d\le c_1\Lambda,\qquad C_T\le c_1\Lambda .$$
--   Then
--   1. $2d\le J\le u_0/4<u/4$;
--   2. $T\le C_T\,M^2\ell^2/u\le\ell$.
--
--   These are the scalar parts of Proposition 5.8: the recurrence order is small compared with the agreement interval, and the total drift of the roots of $P$ is at most $\ell$. The hypotheses are exactly the "large $\Lambda$" requirements used; they hold for large $\Lambda$ by (4.3).
--
--   **Formalization Note.** Unlike Proposition 5.8, the requirements on $\Lambda$ and $n$ are explicit hypotheses rather than an eventual quantifier, and the bound $d\le C_dM^2\ell$ (part of the central data) and the height bound $h_A\le C_h\ell$ are not included here.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.5, Proposition 5.8(a),(b) (without the height bound). Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/AngularCount.lean#L673-L729

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount

namespace SymBoolFunc

open Filter Polynomial Real MeasureTheory

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem standing_scalar_bounds (C : CentralData S) (W : WorkingBlock C) (hM2 : 2 ≤ scaleM Λs n)
    (h1 : (scaleM Λs n : ℝ) ^ 3 * scaleR Λs n ≤ n) (hΛ1 : 1 ≤ scaleLam Λs n)
    (hΛc8 : 8 * CDeg ≤ cOne * scaleLam Λs n) (hΛcT : sbCT ≤ cOne * scaleLam Λs n) :
    (2 * C.d : ℝ) ≤ Jpar Λs n ∧ Jpar Λs n ≤ uZero Λs n / 4 ∧ uZero Λs n / 4 < W.u / 4 ∧
    totalDrift C.Pc ≤ sbCT * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 / W.u ∧
    sbCT * (scaleM Λs n : ℝ) ^ 2 * ellOf n ^ 2 / W.u ≤ ellOf n := by sorry

end SymBoolFunc
