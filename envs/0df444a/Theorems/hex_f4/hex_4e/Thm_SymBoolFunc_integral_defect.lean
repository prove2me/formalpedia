-- Prove2me | Theorems.hex_f4.hex_4e.Thm_SymBoolFunc_integral_defect
-- name    : SymBoolFunc.integral_defect
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T20:45:03.475983+00:00
-- url     : https://prove2.me/theorems/f44e40f2-0641-523a-b6d4-16da35292d8f
-- title:
--   Corollary 5.2 (Integral defect)
-- statement:
--   Work under the standing data and central data $(y,P)$ of Theorem 4.1, with $d=\deg P$. Let $t$ be a working block satisfying (W) ($0\le2t<n$, $y_k=Z_k$ for $t<k<n-t$, $u-1\ge u_0$) and (D) ($y_t\ne Z_t$), with defect $\mathfrak e=Z_t-y_t$. Let $A=\sum_{i=0}^{d_A}A_iz^i\in\mathbb Z[z]$ be a short annihilator: $P\mid A$, $d_A=\deg A<2d$, $A_0\ne0$ and $\|A\|_1\le8d^2$. Then, for large $\Lambda$, there is an integer $m\ne0$ with
--   $$A_0\,\mathfrak e=m=\sum_{i=0}^{d_A}A_i\,Z_{t+i}=(A(\mathsf S)Z)_t ,$$
--   where $\mathsf S$ is the shift.
--
--   The defect at $t$ becomes a nonzero integer after multiplication by $A_0$; this lower bound $|A_0\mathfrak e|\ge1$ is what the endpoint test of Section 9 contradicts.
--
--   **Formalization Note.** "For large $\Lambda$" is `∀ᶠ Λ_* in atTop, ∀ᶠ n in atTop`; the statement is quantified over all `Standing`, `CentralData`, `WorkingBlock` with `HasDefect`, and `ShortAnnihilator` data.
-- source:
--   X. Sun, C. Wang, Degree Lower Bounds for Symmetric Boolean Functions, arXiv:2611.26446v1, https://arxiv.org/abs/2611.26446, Section 5.1, Corollary 5.2. Lean source: https://github.com/wcgbg/sym-bool-func-deg/blob/4d9a59ca028f5098e3cd303ebea71ac7882a842c/lean/SymBoolFunc/RecurrenceArithmetic.lean#L262-L325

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

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n}

theorem integral_defect :
    ∀ᶠ Λs : ℝ in atTop, ∀ᶠ n : ℕ in atTop, ∀ (S : Standing Λs n) (C : CentralData S)
      (W : WorkingBlock C) (_ : W.HasDefect) (A : ShortAnnihilator C),
      ∃ m : ℤ, m ≠ 0 ∧ (A.A.coeff 0 : ℂ) * W.e = m ∧
        (m : ℂ) = ∑ i ∈ range (A.A.natDegree + 1), (A.A.coeff i : ℂ) * S.Z (W.t + i) := by sorry

end SymBoolFunc
